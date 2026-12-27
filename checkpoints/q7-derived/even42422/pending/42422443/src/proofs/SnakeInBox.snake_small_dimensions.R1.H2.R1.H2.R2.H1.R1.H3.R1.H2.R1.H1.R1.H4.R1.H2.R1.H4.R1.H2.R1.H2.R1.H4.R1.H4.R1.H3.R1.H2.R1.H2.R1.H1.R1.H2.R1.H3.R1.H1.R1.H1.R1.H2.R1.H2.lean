import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 990895278289027120) (lf 57349)) (node (lf 1319055) (lf 1135026961187029016) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 136353804124246) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 7674512142180183867400) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2885787659) (lf 3244397) (lf 8117477222917199183932) (lf 2885787659)) (node (lf 11342766217) (lf 95668786282536) (lf 11342766217) (lf 11342766217)) (node (lf 14832722061) (lf 1004403881369075724) (lf 14832722061) (lf 14832722061)) (node (lf 132507124990160) (lf 8707800026287440527368) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114908697059469) (lf 9663873040) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284441139) (lf 963886874261880876) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 105015306240048) (lf 696403) (lf 696403)) (node (lf 16980599019) (lf 747678908983590932) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054144109948558278664) (lf 119856431841296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105565532897448) (lf 14630469684) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956933029675210) (lf 1062972120894373958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 6936804525309719674918) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3350935) (lf 990907372917112880) (lf 1597587)) (node (lf 4362346525) (lf 1116978477548273692) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 630578720997998600) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 765686706665242632) (lf 1941613) (lf 1941613))) (node (node (lf 24740152582149) (lf 3375481) (lf 936857581124190278) (lf 24740152582149)) (node (lf 1053944579064422538) (lf 9298023796645367906344) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 100949364644900102929432590) (lf 122604942589964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121114677) (lf 747674507178983436) (lf 8121114677) (lf 8121114677))) (node (node (lf 10134659219) (lf 7822176171160722800656) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 837765192095268910) (lf 3557187605) (lf 3557187605)) (node (lf 120960574963860) (lf 14966128688) (lf 120960574963860) (lf 120960574963860)) (node (lf 139105067180253) (lf 6936777493816350752788) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 92362466721816) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 136351656640566) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 114356189388880) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326221) (lf 846770192460939306) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 846774593460338738) (lf 2617319431)) (node (lf 1867908) (lf 100066027552796) (lf 1867908) (lf 1867908)) (node (lf 860231) (lf 1004406080123928584) (lf 860231) (lf 860231)) (node (lf 1135039063399416036) (lf 990866690986606600) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3408255) (lf 1062968266563846232) (lf 1171471)) (node (lf 96218744414351) (lf 1080959575597105196) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 990873288258060308) (lf 5436465169) (lf 5436465169)) (node (lf 16712130791) (lf 990868890009862156) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 783705503489703952) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 113261375242286) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1004413779926663224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056863) (lf 7969840197942238478356) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736230924) (lf 138546786959384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 113262583201856) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 118760074444888) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 8707709972986590625834) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677795333) (lf 3539287) (lf 8707773031077955321912) (lf 1677795333)) (node (lf 819750800968704134) (lf 131951865233436) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 58829979639883) (lf 105012488110088) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 7674692286165279014920) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 13087752250) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446959) (lf 864793387331960876) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 105014501376038) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775325369) (lf 7969840193544191967244) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691192343) (lf 100065222246416) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 1135007169977434164) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221012) (lf 122608163815484) (lf 136354006221012) (lf 136354006221012)) (node (lf 2023647) (lf 8117540251321749930004) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 12214255640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 119860592590926) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 630578717843881992) (lf 7047274567) (lf 7047274567)) (node (lf 3506473) (lf 97863514603568) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 90119) (lf 3391797) (lf 945864778902454320) (lf 90119)) (node (lf 1269903) (lf 1117024657037197336) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 136354072559706) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 666607518621007880) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3375473) (lf 8707800054874742849596) (lf 9597722763)) (node (lf 1400875) (lf 954855485616848936) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 1004411577950584844) (lf 15906513037) (lf 15906513037)) (node (lf 1990771) (lf 972852293282758664) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817677) (lf 702640709660016656) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 1117009263874179116) (lf 102816619585683) (lf 102816619585683)) (node (lf 729173) (lf 122608163455024) (lf 729173) (lf 729173)) (node (lf 16846315707) (lf 7969759133148945661972) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 9150666003643397701648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1116998273120780456) (lf 1135039055815114804) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956382669815962) (lf 972888583004946506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 8117414160427787976742) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 118754235842608) (lf 1409359877)) (node (lf 10805813393) (lf 7084333436405832597532) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 860278797419986952) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930605) (lf 7674611221371986198536) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652990688889487364) (lf 3506553) (lf 990900776652734534) (lf 9887652990688889487364)) (node (lf 33538124898317) (lf 9150539916047970631720) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 81370236190740) (lf 131405666967751) (lf 131405666967751)) (node (lf 8120868917) (lf 8707610877302113878028) (lf 8120868917) (lf 8120868917))) (node (node (lf 12013723795) (lf 9297915697060171284496) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 1135002771930906670) (lf 4094074901) (lf 4094074901)) (node (lf 47834326425623) (lf 1004403883919212594) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653501) (lf 6936804515414115024916) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 11274616856) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 105565599039546) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353237) (lf 972892981051457618) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 990885382684278826) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 972875383026942002) (lf 9597689991)) (node (lf 56628540137479) (lf 9150422815860589019164) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973270537) (lf 909832137216704520) (lf 5973270537) (lf 5973270537)) (node (lf 7584210991) (lf 7305712368694143107080) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 855780147877691534) (lf 102258474123308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448465) (lf 1062930883168428052) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 801717706465624076) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 8043564121643404345360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 8855419035764380090414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1004421476508172344) (lf 1777753) (lf 1777753)) (node (lf 974943) (lf 7674737328758622568468) (lf 974943) (lf 974943))) (node (node (lf 103914386186381) (lf 11677319192) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 9298113881832055013440) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 1062968266563772504) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 936842187961401386) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751668233) (lf 3244381) (lf 7969939296925250109496) (lf 2751668233)) (node (lf 1384489) (lf 9298275991627431346204) (lf 1384489) (lf 1384489)) (node (lf 1486246157188947978) (lf 1062924286098661384) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 62129722499121) (lf 846751503716155400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175854089) (lf 14362894422) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672361) (lf 1116994970222805036) (lf 62125695672361) (lf 62125695672361)) (node (lf 133605361377491) (lf 860288695306485802) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315055288) (lf 8117459182130410602508) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642899) (lf 7600923328666862616592) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023605) (lf 1080966172666970164) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644776150) (lf 936857580520210502) (lf 16644776150) (lf 16644776150)) (node (lf 9445859000902036996286) (lf 8707854076080038838292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 954868679756480536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 9150666037728258162766) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 909828284765110320) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1062958370958917680) (lf 1106053)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 141300197728441) (lf 138554572243056) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846266603) (lf 6567788562548890320904) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3482023) (lf 972880880585080892) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1134999473396023336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332376204) (lf 1004417075508805644) (lf 129756332376204) (lf 129756332376204)) (node (lf 7718199347) (lf 1062924286098735112) (lf 7718199347) (lf 7718199347))) (node (node (lf 936828446616682632) (lf 7822122127965194256400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133053390700723) (lf 1135026961187029036) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241820693) (lf 115461539381296) (lf 6241820693) (lf 6241820693)) (node (lf 9298289549712696230074) (lf 891794094777827348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 85764859985944) (lf 6107144219) (lf 6107144219)) (node (lf 67623924949035) (lf 8855301946572114755638) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 111057654505546) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 909818391173873702) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3178821) (lf 129749620686896) (lf 172037)) (node (lf 319523) (lf 819740897712701468) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 74771018940424) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441600868396) (lf 801715503818473480) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 86321394720907) (lf 3244411) (lf 990902975675990090) (lf 86321394720907)) (node (lf 59927477755949) (lf 9150666016837537234984) (lf 59927477755949) (lf 59927477755949)) (node (lf 113813078204559) (lf 1004411578487455764) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238753845300) (lf 7305676342096147333132) (lf 1675407238753845300) (lf 1675407238753845300))) (node (node (lf 14161436819) (lf 837748699420786704) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 9150404811357684154414) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 936846585403932722) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606910140) (lf 7748461254658811691028) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129505521677) (lf 95660598984728) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1004423677276291154) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293461) (lf 6936804527508742930474) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 8117414170323392626744) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 9150449837458353291292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 663561) (lf 1004417075240370184) (lf 663561) (lf 663561)) (node (lf 16175194319) (lf 6936804508817045258248) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 360483) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365801) (lf 131948911951916) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 7674674273965792755724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670533) (lf 9297942718657935556624) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901719) (lf 1062954527768805432) (lf 8120901719) (lf 8120901719)) (node (lf 2105583) (lf 7748569341049868779540) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 105557411659800) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311917) (lf 136352327729216) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 122610311299164) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 1062942977796407338) (lf 3522847) (lf 3522847)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 990893080071340088) (lf 756683911430455428)) (node (lf 57727112241161) (lf 864783491727196200) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 860278797688422412) (lf 13893197963) (lf 13893197963)) (node (lf 111225898279995991999184944) (lf 8117459179931387346952) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26940249612297) (lf 702640708586242064) (lf 26940249612297) (lf 26940249612297)) (node (lf 35737416572945) (lf 12885426220) (lf 35737416572945) (lf 35737416572945)) (node (lf 8043744303020015894674) (lf 936842187357421610) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 936825695286984716) (lf 8389615723) (lf 8389615723))) (node (node (lf 963870385950048390) (lf 9150449830861283524624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953443865) (lf 1080969471201902644) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398278171) (lf 972886383981690950) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067521) (lf 828753594659766310) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 1135012667535654936) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 9298140914424935563348) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 8707493781512778776584) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 990893079265738800) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 972891874627551280) (lf 1138823)) (node (lf 8191210140627507527822) (lf 864776894657429532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 118760074371160) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943787) (lf 7748380183268449107976) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3277173) (lf 1062952873401057340) (lf 13624500363)) (node (lf 102266259726474) (lf 7822284270745919422504) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535523139655) (lf 990868890211549196) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 7674512144379207122956) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 756683905188560912) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1117024657037197356) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785941) (lf 120952655151152) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389501021) (lf 990873288056373268) (lf 8389501021) (lf 8389501021))) (node (node (lf 12550643867) (lf 10469212184) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 116560447045686) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 945870277333106768) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326217) (lf 972868785957175334) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8707691962986127622194) (lf 10000375941)) (node (lf 1376388) (lf 10469408796) (lf 1376388) (lf 1376388)) (node (lf 1035945575395639430) (lf 860285394489851912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 909801896485978120) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731940485) (lf 3506557) (lf 1062963868517335120) (lf 9731940485)) (node (lf 26941189349415) (lf 837765192095219756) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 1004417076045676564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 846753699786522636) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465171) (lf 9664036880) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 105564793733166) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 860290895269298232) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060608667254972) (lf 8707691946493453205524) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51131384569869) (lf 116553870049304) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 119859250413626) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 1062972121699680338) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 8707691958588081111082) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 7969885253729721565240) (lf 13356032135)) (node (lf 100616656707719) (lf 8855392004271011168284) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094281) (lf 1004421473286946824) (lf 7047094281) (lf 7047094281)) (node (lf 16040911055) (lf 828737105206640648) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 113254932578339) (lf 11745222795) (lf 11745222795)) (node (lf 35737416622121) (lf 12214255660) (lf 35737416622121) (lf 35737416622121)) (node (lf 12470512451469814947858) (lf 860290894061338662) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8121032761) (lf 8707691942095406694412) (lf 8121032761) (lf 8121032761))) (node (node (lf 116558232961156) (lf 9664102416) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558569) (lf 954863182198259764) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 972880879981101116) (lf 5973385241) (lf 5973385241)) (node (lf 2056431) (lf 8707800032884510294036) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 131948911951896) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 9298276011418640646208) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 129757338239080) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 936846584397054000) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92368641532036) (lf 3342691) (lf 7969885255928744820796) (lf 92368641532036)) (node (lf 10920724719606218145800) (lf 1116985074618040360) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832771275) (lf 105012756086796) (lf 14832771275) (lf 14832771275)) (node (lf 111225898279994892218925104) (lf 909801898499457032) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 79168327057424) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 91880723694654925561987088) (lf 981897974504865836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 105014769811498) (lf 1744981) (lf 1744981)) (node (lf 8255266875) (lf 990868890815528972) (lf 8255266875) (lf 8255266875))) (node (node (lf 48929945329673) (lf 8855391997673941401616) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719529) (lf 14227767348) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 108864469794886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050873) (lf 945847186716229670) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 1117009263874179096) (lf 778263) (lf 778263)) (node (lf 516143) (lf 9150666041026793046100) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 6567707497755597504520) (lf 8121098345) (lf 8121098345)) (node (lf 3211569) (lf 909830483788398640) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 103361072824368) (lf 90117)) (node (lf 1564833) (lf 16107044888) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 138552827412566) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7748299118475156291592) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3309933) (lf 909830485801779260) (lf 5033271307)) (node (lf 101716168335497) (lf 8855220874082240544808) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906463885) (lf 860290892316508172) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837136) (lf 8117513223126915891208) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697059465) (lf 1080943082922508304) (lf 114908697059465) (lf 114908697059465)) (node (lf 30240126951443) (lf 981901273039798316) (lf 30240126951443) (lf 30240126951443)) (node (lf 5704933397) (lf 105015708942384) (lf 5704933397) (lf 5704933397)) (node (lf 16980599003) (lf 765693303735009300) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 131951059927056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1116998273120780456) (lf 16107044916) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8191345281055680184474) (lf 936859779543466058) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952513) (lf 7969822193439333613606) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 873778601320824964) (lf 3375425) (lf 115455700910128) (lf 873778601320824964)) (node (lf 2214797329) (lf 1134992876326191132) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 1004379691844468744) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 6789167505832317108232) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957921293) (lf 3424633) (lf 8117540278809540624454) (lf 24740957921293)) (node (lf 33538393350187) (lf 113260972589096) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858300615) (lf 1062926485121916940) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389550133) (lf 6936723446222775697420) (lf 8389550133) (lf 8389550133))) (node (node (lf 10403094675) (lf 92368640737296) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 864786790262145070) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960776315028) (lf 129755190755376) (lf 120960776315028) (lf 120960776315028)) (node (lf 139105067180221) (lf 7969795161945964691476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 819747494782369816) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 138550679928886) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 122609505992784) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 891806189405732906) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 8707709977384637136946) (lf 2617368583)) (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 581641) (lf 891817738707189768) (lf 581641) (lf 581641)) (node (lf 1957999) (lf 74773770403848) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 3506559) (lf 1140973579) (lf 1140973579)) (node (lf 131403384971431) (lf 1116988373152940076) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 1004423673115541524) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 76972793659404) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 6715398548333900709904) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 116559910174766) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 936853738202202168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007727) (lf 8117414150532183326740) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 95661001654296) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064438813) (lf 116561118134336) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 118754235899992) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 7674737340853250474026) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 7969930289725995352120) (lf 22541666230281)) (node (lf 1035923583082487942) (lf 136349911810076) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1486246157188972619) (lf 74773770788872) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129722695761) (lf 7748479262460251439112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 13087801408) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 954865381221548076) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 122606687420454) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956054201) (lf 846753702739410956) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838675991) (lf 8855256889685120040976) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 864793387331960884) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376788) (lf 1062954528037240892) (lf 14564376788) (lf 14564376788)) (node (lf 2023615) (lf 972858890352525332) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 1080963973643681816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 131955220676686) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 6789032397843495747592) (lf 7047274535) (lf 7047274535)) (node (lf 3522857) (lf 1062947375842476080) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 972886377069330480) (lf 155655)) (node (lf 1564827) (lf 756690502258327580) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288176160) (lf 138553095848026) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8255266891) (lf 8707529810309797806088) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3408241) (lf 8117513251714218213436) (lf 10403029131)) (node (lf 32438747504683) (lf 981877083783725096) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611341) (lf 909804096918732812) (lf 15906611341) (lf 15906611341)) (node (lf 942163) (lf 8707836055084459556872) (lf 942163) (lf 942163))) (node (node (lf 114909770817673) (lf 6420169578360718196752) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213631667) (lf 1135023662652096556) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385237) (lf 122609103093808) (lf 5973385237) (lf 5973385237)) (node (lf 16846250203) (lf 765693307493105684) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 9298239956233342550032) (lf 1269787) (lf 1269787)) (node (lf 136352328261800) (lf 102266795671606) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810525) (lf 972888576562495562) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 846767996390572070) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73733) (lf 3506497) (lf 1062968266563715120) (lf 73733)) (node (lf 12953329821) (lf 7822203199355556839452) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511622) (lf 1004393985495842824) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1639378441600868458) (lf 7969759126551875895304) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9887652997286160605194) (lf 3539321) (lf 1062958370959196230) (lf 9887652997286160605194)) (node (lf 59927477723179) (lf 131952670539816) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 122605479002132) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389304373) (lf 765688905688498188) (lf 8389304373) (lf 8389304373))) (node (node (lf 14161207443) (lf 783705503087034384) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782356) (lf 7084369475098456277038) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 103367511432038939215151126) (lf 891817741525762098) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224522429) (lf 7305739396888977145876) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15944730714125) (lf 1080956277062172696) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 8855301948771138011194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 972892974609006674) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 93465468076074) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 1062947375842918450) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 7822284264148849655836) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047012361) (lf 909801897895477256) (lf 7047012361) (lf 7047012361)) (node (lf 7449731119) (lf 7748434226463977652232) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 10469269532) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260774) (lf 105557411659820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 1062972117538930708) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577781975) (lf 8707664920497642422284) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 95667175669776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 9298140893534214635566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 990896933730746424) (lf 5973401685) (lf 5973401685)) (node (lf 115457138689183988937637950) (lf 8117459186528457113620) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730843) (lf 1080959575597105176) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 117660629778496) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 1062972122102333528) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 8707800044979138199594) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3277149) (lf 8117540271112959230008) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 783718697226567720) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519692063694858) (lf 1062972116733624328) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 70926084153393) (lf 8707709954294892953608) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175837705) (lf 16107724912) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 1135009369000722476) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410953375891) (lf 1004403883382341674) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905708208312) (lf 891789699013197836) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12282159239) (lf 7822284257551779889168) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 1135009369000722484) (lf 31339638497305) (lf 31339638497305)) (node (lf 16644776148) (lf 1004417079401119814) (lf 16644776148) (lf 16644776148)) (node (lf 2105473) (lf 1062930883168501780) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 12885426200) (lf 270359) (lf 270359)) (node (lf 1135012671898730652) (lf 8043744303011894837332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 936849882931986480) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 972888576092618800) (lf 1138821)) (node (lf 1826967) (lf 8855193845887406506012) (lf 1826967) (lf 1826967)) (node (lf 141300197728417) (lf 138555109113976) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3506545) (lf 8707836083671761879100) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 7084369471799921393704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129757137682572) (lf 945832893937762316) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880275) (lf 666609713886167052) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155233932) (lf 85771570872336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133053122240658) (lf 16107044908) (lf 133053122240658) (lf 133053122240658)) (node (lf 696341) (lf 122609640030256) (lf 696341) (lf 696341)) (node (lf 2072701) (lf 936830091722620948) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 85765396856856) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 9150449851752004452406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 122609103339594) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 936839988938145830) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 6936804531906789441586) (lf 9463472261)) (node (lf 352291) (lf 837755296490618908) (lf 352291) (lf 352291)) (node (lf 1035945575865442498) (lf 105012487651336) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091627) (lf 828737101985349640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940491) (lf 3375485) (lf 1062960569982451786) (lf 9731940491)) (node (lf 59926672416781) (lf 9298239969427482083368) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 909808494965243924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675407239156498484) (lf 765688909446594572) (lf 1675407239156498484) (lf 1675407239156498484))) (node (node (lf 7748434236364146507923) (lf 864770297587662864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7084387489496965791790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 972882534818578482) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606779068) (lf 7969822183543728963604) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537050976269) (lf 3490021400) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 115455701016658) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 7305739408983605051434) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 846777891995222072) (lf 13355835527)) (node (lf 100617059377319) (lf 9298023790048298139676) (lf 100617059377319) (lf 100617059377319)) (node (lf 860249) (lf 945830694914506760) (lf 860249) (lf 860249)) (node (lf 16175194287) (lf 7305739390291907379208) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 1597484) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622125) (lf 138546787024940) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033618231379) (lf 1004400584578973734) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 7969822179145682452492) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 819734300642934800) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813353) (lf 9150666020136072118318) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401625) (lf 1062972119954849848) (lf 5973401625) (lf 5973401625)) (node (lf 2105567) (lf 7969930269934786052116) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 116553870114840) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1062970465587028060) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 828760191729549360) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 8707854095871248138296) (lf 79174032212100)) (node (lf 31339370061833) (lf 954855485616783400) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772377291) (lf 747674510333100044) (lf 15772377291) (lf 15772377291)) (node (lf 111225344864161882050265136) (lf 891787499989942280) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398537) (lf 756683904919994384) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446953) (lf 1080969471201902636) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929188018558074372242) (lf 1004418177033715754) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615707) (lf 8707800028486463782924) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 9298023783451228373008) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023593) (lf 1116998268757737524) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626206978123) (lf 1004421477447696454) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 846767993437683750) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 13825064984) (lf 221199) (lf 221199)) (node (lf 532543) (lf 131955623329876) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 6124985639985762959368) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440943) (lf 101162049536048) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 990906273405468720) (lf 1204359)) (node (lf 1318945) (lf 954848888547016732) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 14966128703) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 7969741112153366380552) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 8117477228414757322822) (lf 7453250302387237781643)) (node (lf 128655344124075) (lf 105564391079976) (lf 128655344124075) (lf 128655344124075)) (node (lf 61028197556295) (lf 1004423672578670604) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 7969660049559096819724) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 6420223621556246741008) (lf 3422724115) (lf 3422724115)) (node (lf 3825639475) (lf 1135039055815114796) (lf 3825639475) (lf 3825639475)) (node (lf 121510599237781) (lf 6979838000) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389500989) (lf 81370840170516) (lf 8389500989) (lf 8389500989))) (node (node (lf 14698127515) (lf 1080949679992307736) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 9150539923744552026166) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287667228) (lf 972891875097378896) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3178765) (lf 1062940778773151782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3342661) (lf 7674692309255023198258) (lf 1155205)) (node (lf 1867944) (lf 1080949679992504348) (lf 1867944) (lf 1867944)) (node (lf 8486466157489704943750) (lf 1004400582565707784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 936823494652854280) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 3539325) (lf 8117540285406610391122) (lf 10537279629)) (node (lf 91277957943850287122169870) (lf 864786790262095916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 945837291984273428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 891789696731316236) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 1080943082922672144) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 8855301942174068244526) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1004406083345154104) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 7305757411287486660628) (lf 1056891) (lf 1056891))) (node (node (lf 85835946946058649289785356) (lf 360472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 131953878499386) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 990910678095855704) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 7453331375972059414570) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 891813888269008952) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159817) (lf 990896930509520904) (lf 7047159817) (lf 7047159817)) (node (lf 16040911023) (lf 8707691939896383438856) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 117653515960355) (lf 13892706443) (lf 13892706443)) (node (lf 26941189333009) (lf 1080963973643681836) (lf 26941189333009) (lf 26941189333009)) (node (lf 12470512453668838203410) (lf 1004411579695415334) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8120901689) (lf 7305757406889440149516) (lf 8120901689) (lf 8120901689))) (node (node (lf 954848892909928580) (lf 1080943082922737680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558553) (lf 12214255668) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426865689) (lf 1004423675799896124) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056415) (lf 7969939277134040809492) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 136347495333912) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 116562057658446) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 5460866824533992112136) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3309863) (lf 945853783786012720) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3211625) (lf 8117459208518689669180) (lf 1138699)) (node (lf 10920940892388331929608) (lf 1134999473395957800) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15906513099) (lf 76972189679628) (lf 15906513099) (lf 15906513099)) (node (lf 132507192107217) (lf 8707773004689676255240) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 82209907429036952849072136) (lf 819734300642705424) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 91882494582086001678942224) (lf 13825065004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241820755) (lf 93465468461098) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 1062926485121990668) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846101) (lf 9150539902853831098384) (lf 48932092846101) (lf 48932092846101)) (node (lf 136902151184567) (lf 1080980466318344244) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 108858631249990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050865) (lf 972868784883105830) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 1135023662652096536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 9298239993616737894484) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 6789068426640514777096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 936852081955274800) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 1062952873400696880) (lf 155653)) (node (lf 1826977) (lf 16643981336) (lf 1826977) (lf 1826977)) (node (lf 35738222010417) (lf 9150666042126304673878) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449976939) (lf 7969660047360073564168) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3342701) (lf 8117504244514963456060) (lf 2885804043)) (node (lf 12416524425) (lf 819747494782468136) (lf 12416524425) (lf 12416524425)) (node (lf 15906611409) (lf 846753702135431180) (lf 15906611409) (lf 15906611409)) (node (lf 140753663541456) (lf 945830695518486536) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 88520417976457) (lf 1116971880478343184) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 14227767340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933397) (lf 122607894986800) (lf 5704933397) (lf 5704933397)) (node (lf 16980598971) (lf 6789167512429386874900) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 136349106503696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136352328261814) (lf 16643981364) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 945866978798223434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1157563659344281792) (lf 828753597881057318) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1062964968028782640) (lf 1089541)) (node (lf 4362346521) (lf 783712100559470620) (lf 4362346521) (lf 4362346521)) (node (lf 21743960068) (lf 860268901815189512) (lf 21743960068) (lf 21743960068)) (node (lf 62129722712109) (lf 6936741458422261956616) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 972886378143219782) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 116559507521576) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967755) (lf 1062972117002059788) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389599317) (lf 7674593209172499939340) (lf 8389599317) (lf 8389599317))) (node (node (lf 12013707411) (lf 8855193839290336739344) (lf 12013707411) (lf 12013707411)) (node (lf 4094107701) (lf 11677368366) (lf 4094107701) (lf 4094107701)) (node (lf 1761367) (lf 129749620613168) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 8117369114535909539860) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 864783491727163416) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 9150666024534118629430) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 1062963868517261392) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 909820588183650346) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 891810589734125618) (lf 4764852231)) (node (lf 56628540203047) (lf 102265050841116) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094343) (lf 891787499385962504) (lf 7047094343) (lf 7047094343)) (node (lf 7584211051) (lf 1062924286098276360) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971407) (lf 1135002771930857516) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 81370840555540) (lf 7583965201) (lf 7583965201)) (node (lf 16712130743) (lf 1062926485121531916) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 7084333429808762830864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 8855392014166615818286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1004418177973239864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007711) (lf 846758100785922068) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186389) (lf 819750793317302296) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 8855392024062220468288) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 122610042863704) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 891806191687614506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1677860873) (lf 3539291) (lf 936849884542795832) (lf 1677860873)) (node (lf 1035927981128999046) (lf 138548935098396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1486237360290619402) (lf 122604674154504) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129722695729) (lf 7969840191345168711688) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 12482723884) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410819158163) (lf 1062954526560845862) (lf 120410819158163) (lf 120410819158163)) (node (lf 140754200477912) (lf 8707709956493916209164) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838921751) (lf 9150404794865009737744) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 954865381221548084) (lf 35737953542185) (lf 35737953542185)) (node (lf 136354006221012) (lf 1062952873400983612) (lf 136354006221012) (lf 136354006221012)) (node (lf 1958111) (lf 8707836061681529323540) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 1116992771199516696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105565801365660) (lf 136353267253326) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449927719) (lf 6936606350433440595976) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 846777889042399280) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 990900775847247920) (lf 155659)) (node (lf 1826971) (lf 756690502795198492) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268019740704) (lf 9298239996915272777818) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181262891) (lf 6272640657369000624136) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3441009) (lf 945859282820808764) (lf 11476770955)) (node (lf 32438613270539) (lf 11274715176) (lf 32438613270539) (lf 32438613270539)) (node (lf 129757137731786) (lf 1004413776973873164) (lf 129757137731786) (lf 129757137731786)) (node (lf 942131) (lf 990866691792273416) (lf 942131) (lf 942131))) (node (node (lf 720655664502898824) (lf 702640710196887568) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 14362001452) (lf 133603213598867) (lf 133603213598867)) (node (lf 761941) (lf 114355585286192) (lf 761941) (lf 761941)) (node (lf 16846250171) (lf 828743699055116308) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 9298275985030361579536) (lf 1946378259) (lf 1946378259)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1004421477716131914) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 8707709970787567370278) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 120953259130928) (lf 1409392645)) (node (lf 12953329809) (lf 95667980976156) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 860280996443275272) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750572) (lf 765686710423339016) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 9887652997285959254020) (lf 3187075) (lf 945866979402203210) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 136350717116456) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 860288693830090772) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675407239156744276) (lf 6789167508031340363788) (lf 1675407239156744276) (lf 1675407239156744276))) (node (node (lf 12013756563) (lf 79168327221264) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 1004411580500721714) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104127525053) (lf 7453313349478921994260) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069845) (lf 1116985074618007576) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 9150449853951027707962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1004421478253002834) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522833) (lf 1062942977795948586) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 7674692312553558081592) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 105563585773596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 729169) (lf 1004413776705437704) (lf 729169) (lf 729169)) (node (lf 16175194347) (lf 801715507442368520) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 13087506460) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260750) (lf 116553870114860) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948497) (lf 860280998456541222) (lf 16174948497) (lf 16174948497)) (node (lf 16577781943) (lf 6936804511016068513804) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237060) (lf 8855220860888101011472) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 105015709335608) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105595) (lf 891794097059708948) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 1116988373152940056) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 120959097700444) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 972870984980430890) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 972878681561825336) (lf 92918464454791)) (node (lf 26940786663433) (lf 92362466754600) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 860268902083624972) (lf 14698537163) (lf 14698537163)) (node (lf 62129454063665) (lf 7674737322161552801800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 16644595832) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446957) (lf 927847081589604396) (lf 62126769446957) (lf 62126769446957)) (node (lf 133605092909203) (lf 1004406082405629994) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315055288) (lf 8707754992490189996044) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642887) (lf 105562780467216) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119913) (lf 954868679756480564) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 945864779774967878) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 765703203097755686) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 1080969471201902616) (lf 270351) (lf 270351)) (node (lf 138551150198940) (lf 117661971955796) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 8117197971152999383048) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 945857082320945200) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 111057654333488) (lf 1204357)) (node (lf 1564815) (lf 783712100156801052) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 9298276037806919712880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726059) (lf 6936723444023752441864) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3539313) (lf 990895279094595644) (lf 11476885643)) (node (lf 102816082649227) (lf 9150404808059149271080) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137731724) (lf 972882532268441612) (lf 129757137731724) (lf 129757137731724)) (node (lf 16577880243) (lf 6789068428839538032652) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233928) (lf 8855139796094808195088) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133053390676114) (lf 16643981356) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510599237843) (lf 122610042732592) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389615725) (lf 945837291111579668) (lf 8389615725) (lf 8389615725))) (node (node (lf 10537361555) (lf 819740897712504856) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 9298023804341949300790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846287716436) (lf 1062960569982378058) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3318163) (lf 8707800042780114944038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7674674294856513683506) (lf 10000343173)) (node (lf 417827) (lf 864776894657495068) (lf 417827) (lf 417827)) (node (lf 963883583311200390) (lf 74773166424072) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 846751500763267080) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 3391869) (lf 972891875701358672) (lf 10537246859)) (node (lf 59927477723149) (lf 95661001654316) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 1004413777510744084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 8707628891700623392780) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 927820693310373904) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 102266258800686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 105015306682418) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513899808129212) (lf 8117396136133673811988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 100059182366744) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026805) (lf 9298113878533520130106) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 122609640210514) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 7969822195638356869162) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 8707709980683172020280) (lf 11208417415)) (node (lf 96218610196615) (lf 113260167282716) (lf 96218610196615) (lf 96218610196615)) (node (lf 729097) (lf 1004418174752014344) (lf 729097) (lf 729097)) (node (lf 16040943823) (lf 7674674271766769500168) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 138546786959395) (lf 11745239183) (lf 11745239183)) (node (lf 26941189365777) (lf 864791188308672556) (lf 26941189365777) (lf 26941189365777)) (node (lf 50033618214931) (lf 860288695038050342) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147497) (lf 8117396131735627300876) (lf 8121147497) (lf 8121147497))) (node (node (lf 954848892909928580) (lf 864770297587728400) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 9298239972726016966702) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882073) (lf 936852082962071612) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105535) (lf 8117504222524730900500) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 119852807651352) (lf 121508719763613) (lf 121508719763613)) (node (lf 33538661785629) (lf 9150666030031676768320) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892547) (lf 1062972122370768988) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 846774590507466800) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92368171745412) (lf 3260771) (lf 1062950674377801784) (lf 92368171745412)) (node (lf 57728186064937) (lf 11274649640) (lf 57728186064937) (lf 57728186064937)) (node (lf 14698504331) (lf 860280996711710732) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991998988336) (lf 8707754990291166740488) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907356971112272592904) (lf 79167790186512) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62125695639569) (lf 1116998268757737516) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929206032956583854226) (lf 972882534281707562) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615675) (lf 972854492306014220) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 113259361976336) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023577) (lf 1135012667535654964) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626072694859) (lf 990900776048754758) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034753) (lf 891803990382477350) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 981901273039798296) (lf 778267) (lf 778267)) (node (lf 516155) (lf 136353669906516) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 6272559592575707807752) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 1062950674377408560) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 114356189265968) (lf 1204363)) (node (lf 2214830105) (lf 10469343260) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 12818645087) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 747672311913824264) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3342709) (lf 909835983359918150) (lf 1155085)) (node (lf 128654538793098) (lf 8855301938875533361192) (lf 128654538793098) (lf 128654538793098)) (node (lf 43435743043599) (lf 105012756545548) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163082014898) (lf 666609717644263436) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5570207763) (lf 756683905725431824) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834773) (lf 1135043453861691436) (lf 33538661834773) (lf 33538661834773)) (node (lf 120960776315090) (lf 12818645040) (lf 120960776315090) (lf 120960776315090)) (node (lf 8389369917) (lf 1062930883168043028) (lf 8389369917) (lf 8389369917))) (node (node (lf 12550627475) (lf 1116978477548142616) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 119858981978166) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 990906280049344592) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 801734195516145706) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3162439) (lf 7969840214434912895026) (lf 1220741)) (node (lf 15302197380) (lf 1134992876326256668) (lf 15302197380) (lf 15302197380)) (node (lf 663623) (lf 846751500964691976) (lf 663623) (lf 663623)) (node (lf 16980517101) (lf 945830694041813000) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246853) (lf 3359103) (lf 990907373722501202) (lf 10537246853)) (node (lf 91277957943850287122137102) (lf 954858784151683116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 972882532805312532) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 936825693676109836) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1116971880478507024) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 9150449847353957941294) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 891817741928415288) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056887) (lf 7453331363877431509012) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 131948911886360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 136351925076026) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 990910671653404760) (lf 1827031) (lf 1827031)) (node (lf 3522841) (lf 7674692304856976687146) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3424599) (lf 7969903268128231079992) (lf 1122313)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593296392) (lf 990866691188293640) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040714415) (lf 7305757404690416893960) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 426019) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688745) (lf 1116992771199516716) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953392339) (lf 1004421475300212774) (lf 120410953392339) (lf 120410953392339)) (node (lf 66527500640313) (lf 7453331359479384997900) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 116558702747780) (lf 1134986279256490000) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524816023607) (lf 1080963973643681844) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 103361072848956) (lf 8120901657) (lf 8120901657)) (node (lf 2056383) (lf 8117513229723985657876) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 138546787024920) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 9298113889528636407886) (lf 106115557187741) (lf 106115557187741)) (node (lf 1941733) (lf 6124949611188743929864) (lf 1941733) (lf 1941733)) (node (lf 3375401) (lf 972875381952888880) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 891816087292264508) (lf 1006739467)) (node (lf 10920940896786848227336) (lf 7084333443002902364200) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14027415693) (lf 801717705861644300) (lf 14027415693) (lf 14027415693)) (node (lf 141303419347153) (lf 7969930263337716285448) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 82209907429036952849055752) (lf 864770297587499024) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 91882494649641645356941328) (lf 1117005965339246636) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6241820755) (lf 122606955855914) (lf 6241820755) (lf 6241820755)) (node (lf 114248065300118170422165562) (lf 747678905225494548) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 48932092846089) (lf 9298113855443775946768) (lf 48932092846089) (lf 48932092846089)) (node (lf 136901614297257) (lf 1135023662652096564) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 122608834904134) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050817) (lf 91266444820518) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 14362001432) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 119861129461846) (lf 1564859) (lf 1564859)) (node (lf 7584161833) (lf 6936642379230459625480) (lf 7584161833) (lf 7584161833)) (node (lf 3326257) (lf 945859281344233520) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 936857579513495600) (lf 286725)) (node (lf 1269911) (lf 16912449560) (lf 1269911) (lf 1269911)) (node (lf 96716463925156082222497824) (lf 131956025983066) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315742795) (lf 8117233999950018412552) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3285391) (lf 936852083566051388) (lf 5033517067)) (node (lf 101166412513416) (lf 864783491727261736) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832771213) (lf 891789698409218060) (lf 14832771213) (lf 14832771213)) (node (lf 140753663525072) (lf 8707809033486695284744) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 114908697043081) (lf 6198808649475800924176) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 1080980466318344236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241853525) (lf 105015977410608) (lf 6241853525) (lf 6241853525)) (node (lf 16846315739) (lf 6936741465019331723284) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 138548129792016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136351858475176) (lf 16912449588) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029609626) (lf 1004418179181199434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 7674692302657953431590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3440961) (lf 990910671452045360) (lf 872488965)) (node (lf 4362346513) (lf 6862972507520915324956) (lf 4362346513) (lf 4362346513)) (node (lf 5839118407) (lf 1004384089891045384) (lf 5839118407) (lf 5839118407)) (node (lf 68726792478765) (lf 7305676339897124077576) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887580933094851559428) (lf 3473785) (lf 8707836089169320017990) (lf 9887580933094851559428)) (node (lf 59926672416811) (lf 8855392010868080934952) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858300559) (lf 860278798225293332) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599285) (lf 747674510937079820) (lf 8389599285) (lf 8389599285))) (node (node (lf 14161191059) (lf 9150341744470226436112) (lf 14161191059) (lf 14161191059)) (node (lf 3825639445) (lf 1080959575597154350) (lf 3825639445) (lf 3825639445)) (node (lf 65426781003847) (lf 860288695843356722) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224653533) (lf 801722104512135188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 954855485616750616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 7822284280641524072506) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 1062972121565462608) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440913) (lf 972870983906361386) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 8707800049377184710706) (lf 4765048839)) (node (lf 56628003266567) (lf 8855274910680699322396) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047159879) (lf 1004411577682149384) (lf 7047159879) (lf 7047159879)) (node (lf 7584211023) (lf 6936777487219280986120) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 79167790276624) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 100059182432300) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 122605479460884) (lf 16174948559) (lf 16174948559)) (node (lf 16577880279) (lf 6789203536828359393292) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371656237074) (lf 7822203192758487072784) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 972882535221231672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 8707709960891962720276) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 864786790262095896) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 9150539929242110165056) (lf 68723570860061) (lf 68723570860061)) (node (lf 1594336947366314018) (lf 1062968272133914712) (lf 1594336947366314018) (lf 1594336947366314018)) (node (lf 3490077) (lf 909820590197129258) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751602697) (lf 3178845) (lf 8707800052675719594040) (lf 2751602697)) (node (lf 1035927981531652230) (lf 9298239962830412316700) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486246156383641610) (lf 1062954524547579912) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 70926084186161) (lf 8117414143935113560072) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26939175854093) (lf 14228676692) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 1080966172666970156) (lf 26941055115281) (lf 26941055115281)) (node (lf 133604958691475) (lf 105014769352746) (lf 133604958691475) (lf 133604958691475)) (node (lf 140754200477880) (lf 7674737324360576057356) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 12482723892) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354006221012) (lf 1062972120223285308) (lf 136354006221012) (lf 136354006221012)) (node (lf 1958079) (lf 990873288862040084) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 12482723864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551351550138) (lf 138552290541646) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 891813885987192880) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424567) (lf 108858631045168) (lf 9518673074317735018500)) (node (lf 1237135) (lf 7084306414808068325404) (lf 1237135) (lf 1237135)) (node (lf 106115557171361) (lf 136355548954736) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040960235) (lf 747672308155727880) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3457393) (lf 8117540273311982485564) (lf 13624254603)) (node (lf 90067113590792198824411146) (lf 1080956277062271016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120960239353996) (lf 936825694683004940) (lf 120960239353996) (lf 120960239353996)) (node (lf 8255332403) (lf 8707854069482969071624) (lf 8255332403) (lf 8255332403))) (node (node (lf 7674566190327676371080) (lf 7084252365015470014480) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102266796662930) (lf 14630469676) (lf 102266796662930) (lf 102266796662930)) (node (lf 6241820693) (lf 122609505796144) (lf 6241820693) (lf 6241820693)) (node (lf 16846119099) (lf 846758097833033748) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 756690501989793816) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 105565330604086) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 990902975072010314) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227907) (lf 7674737338654227218470) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106501) (lf 3547567) (lf 1062970465587003440) (lf 106501)) (node (lf 105563922071696) (lf 8855220867485170778140) (lf 105563922071696) (lf 105563922071696)) (node (lf 118211393151111) (lf 1004396184519131144) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441399517228) (lf 8707628889501600137224) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9887652997286160605188) (lf 3219847) (lf 972888577166475338) (lf 9887652997286160605188)) (node (lf 33538393350157) (lf 138549740404776) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532717255) (lf 891794096455729172) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675405039730589748) (lf 6936741460621285212172) (lf 1675405039730589748) (lf 1675405039730589748))) (node (node (lf 14161240211) (lf 819734300642869264) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 8855256906177794457646) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 936853737799548978) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910172) (lf 7674674278363839266836) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 18143888187405) (lf 1134999473395925016) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 9298023806540972556346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 990907373118521426) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 6936777505910978658346) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 7969840217733447778360) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 8855301932278463594524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860241) (lf 936823495659749384) (lf 860241) (lf 860241)) (node (lf 16175194343) (lf 8707664918298619166728) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 1080956277062172707) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 426028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773392) (lf 105014500917286) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577650871) (lf 7305739392490930634764) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 9150368766067990708240) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 136351119769646) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 122607895380024) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105591) (lf 909808495569223700) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 100059182432280) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221912093) (lf 131954281152576) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 120953259155548) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 8707836073776157229098) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 8707836081472738623544) (lf 92918464454789)) (node (lf 57727649128487) (lf 837761893560320040) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 666609717040283660) (lf 15772278987) (lf 15772278987)) (node (lf 111225898279995991999184976) (lf 7969885227341442498568) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44533509398541) (lf 16913031292) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695672337) (lf 954868679756480556) (lf 62125695672337) (lf 62125695672337)) (node (lf 8929206034056162730178) (lf 1004411579963850794) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200232120) (lf 8117504218126684389388) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14429905047) (lf 8855301925681393827856) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119897) (lf 12885426228) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 1004418178912763974) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 801731996492890150) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 1116998268757737496) (lf 778273) (lf 778273)) (node (lf 138551351550108) (lf 119860995244116) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577781927) (lf 630578721601978376) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 972878680487821360) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 945870276460675120) (lf 1597573)) (node (lf 1826959) (lf 85765396987932) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151800) (lf 122604673818632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 7453232278088559411208) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3178869) (lf 8707854098070271393852) (lf 13624369291)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 972854491702034444) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 6936642381429482881036) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155217544) (lf 9297861653864642740240) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089973376620322962) (lf 16912449580) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311307530389) (lf 120959097602096) (lf 119311307530389) (lf 119311307530389)) (node (lf 8658067565) (lf 972858889278455828) (lf 8658067565) (lf 8658067565))) (node (node (lf 10537361547) (lf 864776894657298456) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 113261912113206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567303803656110108) (lf 1062972121162809418) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3326211) (lf 945847188192903206) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3260741) (lf 828760194950823986) (lf 1122437)) (node (lf 15369314437) (lf 954848888547082268) (lf 15369314437) (lf 15369314437)) (node (lf 1035941177349128326) (lf 122604673695752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484331) (lf 891787497708060680) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720901) (lf 3416479) (lf 8707836094666878156880) (lf 86321394720901)) (node (lf 1433647) (lf 819750793317302316) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 936830092729516052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 828739301008605196) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029715) (lf 954842291477250064) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957927) (lf 7822284274044454305838) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 122607492726834) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548160517701820) (lf 828743702276407316) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51131384569877) (lf 105557411594264) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026797) (lf 117660227125306) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 1062964968028889170) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 828755796904312874) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 7674737348549831868472) (lf 13355901063)) (node (lf 127005338443943) (lf 116558702215196) (lf 127005338443943) (lf 127005338443943)) (node (lf 860169) (lf 972882532000006152) (lf 860169) (lf 860169)) (node (lf 16040943791) (lf 7969822176946659196936) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 13087653934) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688749) (lf 954863182198259756) (lf 62125695688749) (lf 62125695688749)) (node (lf 12470512453668972429395) (lf 1004403883113906214) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121032793) (lf 828739304229896204) (lf 8121032793) (lf 8121032793))) (node (node (lf 116558702747794) (lf 954842291477315600) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136309) (lf 864791188308672564) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901717) (lf 972882535489667132) (lf 8120901717) (lf 8120901717)) (node (lf 2056439) (lf 936830093333495828) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 426008) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 9298239982621621616704) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 129749620686943) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 891810587452260400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92368641532038) (lf 3309923) (lf 7674737350748855124028) (lf 92368641532038)) (node (lf 57727649128457) (lf 1080956277062205480) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 765688908842614796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991730552880) (lf 7969903241739952013320) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429028706310520840) (lf 783705503086870544) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 1135012667535654956) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056095482002) (lf 1004421475568648234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332411) (lf 8707836057283482812428) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 116557896908816) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 13825065012) (lf 66524279021593) (lf 66524279021593)) (node (lf 50033349713947) (lf 1004423676470984774) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657969217) (lf 936839987327270950) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 14227767320) (lf 188431) (lf 188431)) (node (lf 516151) (lf 138552693194836) (lf 516151) (lf 516151)) (node (lf 7584161895) (lf 666607514862911496) (lf 7584161895) (lf 7584161895)) (node (lf 3178801) (lf 891816085010481200) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3522875) (lf 1062963868517138480) (lf 1597579)) (node (lf 2214830097) (lf 1080949679992438812) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 860264503768612872) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 8707610875103090622472) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3252619) (lf 7969930297422576746566) (lf 15944059559947)) (node (lf 128655344099466) (lf 9150449844055423057960) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929465358) (lf 76972794044428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599347) (lf 8707529812508821061644) (lf 8389599347) (lf 8389599347))) (node (node (lf 5570453523) (lf 7084306408210998558736) (lf 5570453523) (lf 5570453523)) (node (lf 4094074931) (lf 819750793317351470) (lf 4094074931) (lf 4094074931)) (node (lf 118761551708308) (lf 6980100144) (lf 118761551708308) (lf 118761551708308)) (node (lf 114852675792889672121417788) (lf 6789203541226405904404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 92361929850904) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 131953610063926) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 990906273606893648) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293453) (lf 828755793683021866) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3424585) (lf 8117414167024857743410) (lf 1105927)) (node (lf 15302197380) (lf 7084369465202851627036) (lf 15302197380) (lf 15302197380)) (node (lf 729159) (lf 860290892048072712) (lf 729159) (lf 729159)) (node (lf 16980484325) (lf 972852292208689160) (lf 16980484325) (lf 16980484325))) (node (node (lf 702640716170477700) (lf 3383707) (lf 990910672257384536) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 11677319212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965263) (lf 972858889748545556) (lf 7583965263) (lf 7583965263)) (node (lf 16712130803) (lf 972854491231944716) (lf 16712130803) (lf 16712130803))) (node (node (lf 29138736029701) (lf 1134986279256424464) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669479) (lf 9298023799943902789678) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1004411580903374904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056879) (lf 7674692292762348781588) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 136347495268376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1004423677678944344) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 846770195413827626) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1140924423) (lf 3490135) (lf 909828286778523704) (lf 1140924423)) (node (lf 127005875364007) (lf 119857237147676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1004423672310235144) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 7453331357280361742344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 1597492) (lf 13892706439) (lf 13892706439)) (node (lf 35737416622097) (lf 1135007169977434156) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 1004423674323501094) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445145505848) (lf 7674692288364302270476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 7084369458605781860368) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 1116992771199516724) (lf 31339772715033) (lf 31339772715033)) (node (lf 136903762043093) (lf 105015977771068) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023663) (lf 945837292588253204) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 864791188308672536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 117661569302606) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 990889780730806320) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1812045835) (lf 3195245) (lf 8707755018878469062716) (lf 1812045835)) (node (lf 12416524455) (lf 7822203205952626606120) (lf 12416524455) (lf 12416524455)) (node (lf 15906611403) (lf 860288693293219852) (lf 15906611403) (lf 15906611403)) (node (lf 140753663541484) (lf 936823496263729160) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724190736521) (lf 954842291477086224) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 1135020364117164076) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 1062942977796333610) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 6936723450620822208532) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 117657408552976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184553) (lf 14362001460) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003407855819) (lf 1062958370959122502) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018097) (lf 801732000116785190) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 14630469656) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 131955757547606) (lf 1564855) (lf 1564855)) (node (lf 8121032745) (lf 7305577260705321746440) (lf 8121032745) (lf 8121032745)) (node (lf 3162419) (lf 972880879511109680) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p37270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4e17582f714ed15362ad854d13f9277e327864d0bb5228e45288a2934b277c54989a506ba268a549c37506c62a4a4efc37706c20dcc4ef4bad975a37b66f681b70372376a6f6ce07036637b25d6cdfd1bca06d47334b938e9e1d5c39744f38d3613ca4f7cb9313dd29265d68a5114920edc51044f3826213ca8dbc4210c3e176a5d6cbad15ea0ee457451b5940a2ab40318984875b0ff41d651b3806e013403847ed90421fb25c9cb9306e20d6c54a4b93953e0d7c5c949ef93ca26b41ac89eea363049c27a51af8b7a15928d6c04d04c946ae2f785eb0ed10c1611a8304a3530b8c59e4bad87860f3c5d651a78846049c27951a58e0a0eb287dc42309e51fbe33b90fb0fdd0af606382bca34708a41f085af233d0ebe1fe83aea3430ff438283aea33f06640f2519d8c3e026414f42cf88020b3a762c3fb04561052757d18b232d3aae7558eb51d5e0a9c7724eb5a1860a8c75a4eab9d563ae41558ec49f830abc7e0428f84660204147519b8596466632d86570bb5465e119808105251f9615687e4a32b115c22190a4a3272c544c280a314c546468c8817d02f23a528c8ced302ee3a6a8c7c27f0692099a8c6c477094a12528c5d0f90f352dce7868e3302f23fba5afce231e0a05e47da49dba1ba276c5b98b5706ea2d7a5b9c35b06c62dca4edd0dd13b6273c1ae89d0a31300f40a951878eae1d343764ea784ee09b475351859c3e39141378e90a30700bc21251818466021c14947e58c1208cc040802f05261f94212483990da20e23d8c86d0f6145fe01d8238a2fb0ddc357517b807609028bcc1b5223e44fc8bbc83b0f6720843d94e838a023a0a8bac5d10ba61c42872c5f121c945ce0a181bca2e319241fc82e3018e0aea445c8b5116e222a8b7c0d5022545b61f1916b8efa106a8b4c6490c5219d28b3c77108114596116841aa2c745443bc8768a2c3107c2df85bd08751ffe0438290822f22b43ff4111822e0804088515f807a08fa8aec2dd05e62512087c0d7021d456e09884f686670fdc1995159883e014c070843aa2af00ec11e51558b7a43ac01181950431454e45f87ee8f8322dc3e051518e021bfc2ed514f845a035408a441d87f61e041bd841ca29b0fec20e514b83e603e22bdc1910af512de2df80e1096d452638384e30b09451e01c91050045451637d81930729450e1fe870d0c9a1da28a0c69b02620c4a0f4c0d5045a04320f3c1e703fa07a2834c5c720d218ba89fc3210a26046c0a545d5812a17542e882a1033a008a00fc01f20d944f60eb8152803f007c22b8e568ddf1c143b446eb8dde1d3c375513b8ef61cba89cc1a902a544de42d88bf0f691e3638c862e803f007c3c651318b9e172421b51278b8e41a643e88ad10e14166332862c9f07181c316478da0b2173c01b80230bba41bc2e591311da600bc893913301ca41a4419878d04721fe413482811f063fbc15982fb056e0ae414e8fb4a0d3447c2128f330a02049c83451358e3618c2899c03700e5449e2ee912720dd44c682c8037089e4484831512f817e070c0e68218a2530e7c10c506b906a220644f8880a0bb074c08280bea0b3013c22090588fcb44a43f247938f26226435848438d9e05bc1a447898b9a0e6418a401f803e44c482e401fa0da44bc83588310f12210c2e4807b003e00642209059086e125c23386070bba41ba897c02f00563b4c72b9123225d41ae21284f9223e14342808f3320d641a4899801f0b9a007427a81a309e6172400c80131a8e352421b853d01b608640e8815aa26344c4899d059088241b2898c5c9003e006421b84a3225f418c896c44f20d944ae4219129915a20c2893c6651fdd449600c801300e5448e00c80132243041c039511f8062144c212511d8a0a04740a5511b8d9e05bc2a147af910e1eba88cc843115a1e6a88bc1630d6a44560c391138dbe44463dd886f11511a0e3288682a21f08040ff82cf0ebe0d2a886c653059d442e1fb81610d6e0cd436f880b117e22820aec7030b09055e0ae801502ad01e604680be80ef01e40088076a2130cf402a82648d0f44140a946818d021d4434351078c0e18ba882c12302420862881c27f047144063ff88ad112d12de32e84b6859b100416647398b7e197425d47378e6e1d3439c50ffa1d6086287ec5bf096d43be87787e4a1f722fc444483d915a210a003c7891079000600380010bc60932401c007000a0c7c40150f9915a1f9287bc71b0c5d43d605f801d02a521663c9885890f71e3443d4803871e1a3418348018f26200a3eac7d5115e2002879c62f21e3210c877c8ad10f9212645787d48593100416447958f2a21223e9c8ad0fa51fa644f87e8a1db049c28b815a8f5322443d450eb82d205b401150e982d6059c011441b87f6106a873c70303361612872c05904c9438e1ee822b0835102e1f9840aa1c3049418950df80da01bc01150dda1ba437c1b7835713bd437e86e8b9306aa27ba86ec36906a20d9c4f24fc185660a947e050db877a2e9a86cc66d0cd241d281dc6d90d5940d681d8325063e40d281dd03b0636413286bc2010412079286ac44108ae114c73750d38ba60c2c13350d18eaa1d340cc83aca19f049401185d90629433686686690cc6400a866d0050cda4262865c7550ea6432602880550431431e17082f7129d431601c815aa1870ad415882ab1d55) (ReplayFast.packedGroup 6 0x4a2e12982cb05921d7c945528d84a60b3c945c20f06954a261c683011faa4a1e188830f025a4522942c5f100b210e28dec0e123794a0e05492818f4220ea93fc5fd04f949f632e84cea4f721ec41952798176043a93bc099053949d601a913f004549ce2898f40a4e3082408a526f8c3e43f2936c5ed0871480e3819202a4d704940ac52698b960a72933c03724cb177412052638b9645ea930c2010835497e12e8309004549763c19164a4b706540cb90dea4b302dc8aa5235831e48d292bc195032e008a91ac3c7246949560b08186a2d708b48b5525386820c4a444c8890ce9466e2fe8067233549460cc91a0a49f1d1c33a524d832a053c0f1524b8c5e49263d08884a48f1b1c3b4464b8c96127a922c6950ed1490e11592418f06106a15dc64b057548fe01e8240a47b476c249523b809e01ca91cc759075d48de0c792358dea0e5a919c615053522663b88898a4631e0c342489988161c7c44c8824a45f094c1a5820f221948b642e852ca457019407d4679818207cc33c5229817a05440f052278696276a43fc87b10fd47de3bb91f6a44b0b241678657053d488e3dc87a6a2a7454c3d152218812477c0c3521fa1d20d2a90ec0cf0941486e3878588a4331af40b2852ca42f005418952158b9a0c4a909c709033a0c341d851f7a3ee478c33a52118f861ee40c148bb8e3e1f263e488baa41f0134131520d853a0ec28a5d14b037d482e0b18186a41347840c052078bba08ea902c19b0b0d480e2368586a40311c404d51dd88da12da457c6f5115e1924145888922a620548ee82baa3ff02ec08951fd88da47ee0d2870f0b0d47e609e81bc8e7f1d7c2a24679872e0a2416646738cf21cfc33951f7844247d63bb840aa3e71eac41551f181aa0b328f7c037047d47b631f872ea3d706d478d51e981aa474a8f3c63f047547963818586a3c720b444a51e18f821eda8efc7bb105547760f98396a22f445c07d51d38ca60b328dec65d05991f8e3f18894a33703ec88b86768f8b03f43d4c7a90f89463e42c8836a31b21548e95179817607828b4c8390f9d1fb63f687d0a2cf146c0ab515d8456453289fc04900960862897c1fb10ed445e3d68894a21f221c2e3510b806e08e282ecde11c8a0ab47104eb59d8640c41568faa93df194c16549a582621a6c18a48c58022006c0ad48c38f72061a163c401058d230601c912e917f10848c648bda31e098a45bc401233522d62aa911691630abc75a48af8ede45a2456c3632215229617291bc857b0fe415e489f934a27ba448c2f522b90fce1f9916690df00c48bc47ff8c1a1ffa2bdc5b50af521b6101910e90a300cc82e482f806244fa206c3f308190aee1fc82ba852708cc149429184660a4219ac3f70669093e118824e849708c4125424d84620932128c23104a10cc61fb8330857f0fe415f4307846a0c1a204c3f30811101e1f98406893f16e424f47cd905e1f32416c82f1059207e417881e902720bc40947e3905e1f8a3dec82f0f791eb641787ac83f721bc0fd47c790de1f1a420c86f10a11eae43787aa904321bc42047bb90de1eea007c821001d1ff641087fc8f4320843d0479990421e62403c821100d1e7e436879e911f2244447485d914a217241fc8a5107d226645b88b4902f22dc40b4809916e202243ac8bf10e91e5e45f879690b722fc42d484d917e213240ac8bf1029202e45f880a910f221c44c486b910e21aa37ec89f0df921a644f8868908b227c42247fb913e1fea3cec89f0f391fe645787f890e322b44384787915a1e1a42ac8ad10a91d2e462874a90f323043a5487791861d2a43ac8bd0e951bf645886fc8b8f21d42e3487390e6171a438c8710b8d1f4643c85c68f9f21dc2e341fb8f9e07ea3e6c7d103f51f2e3e681fa8f2f1f2c0fd400f8f2e003a3c8c791001d1e3e3c7800e8f171e2c00747878f0e003a8edc477094612521c9c3f507250e561fa8394872f0fd41cb45798b6a15e2295c5b70a5514b62db852c894316e4250415d8b7605728d9c281236546961fe91a4a34702ec8d151b1884646c28c0c60d23014766116916ea2b71a6c8ad5131809e44c28a2c3f5228945262dd9148a21b100488650e78b4e439a881c03d22050b2e20082ca897716fc25d45818b76160223bc42108ed12d62df84b4896716fc25944b98b7e12e21a3c3ff068d0d2e1ff834a869b0ffc1a644ef884613ba1d8c3fd07610eae1fe83aa87530ff41d444f7884613da278c42309e110e620f84388a8f16f42a345458b7a15122a1c5bd0a850d161ff834486930ffc1a450e387fa438a21dc41f087510de20f84368867107c2194435883e10d227ac42309e914fe2de853e8a8316f42a0441787f6105a20cc3fb083110561fd84148b1316ec2c445858b7616122c1c5bb0b05161e2dd8586a387107c8e151d78bba455a8b6c22b22d9446e2de911a90870ffc42151d5817645ba8e9c8970d5d1ee645287b8a3a3049c0ad407181aa01c23efc8a50fbd217e437885e901f229440751cf8ca619fa8dcc0112371473641c889aa39708ac20d51c98f62226a8e3c5ef0dcd471631986390bb50b1e3b482c70431470e02c85f10875470606e80d9004546fe78c900103663b028dec2e705d225ba7adc5090a02144c7ad44f3884613ca8ddc40101aa44328dcc5c904791f2641787c895272a4c48c82ed1249)) (q (ReplayFast.packedGroup 6 0xff41dc83cf1591333601e8ccd24ca3392666cccd07fe0ff48c98cd10eba1d541fd8621260a3364398831f0e362dd451e83b916d54c1666683fd07f60f92666c3ff07fa464c668803d0eba1d5420083fb0482172c2ee829b19ca333498281db0e5e0f9a983d24901594c16310875d07fa1d5466c8731063e1c6c981c38f16d54c0604080aca5ff00740ac52fd871e18248cb50c583b2431297cc1e107c94bde51a8a33077628f25abc08d0531201629791a68f631a4408f84d886bf049c0ac4359a5ea33441ac83ff07f64be4653835f0062144c97e8b570d1a0c1440281170f62225c0a486af06ea4bda97ed2f50642334297cc3fd07fe0fec8c992f925fd0e0e97e838286b30ffc1fd838106b14bee34686ae86bf0ff41ff811902360c3c6684359a5f60fec66a930106b20d7c4e8530193420d6c54352ff87fe0fec67092fd170a0e0c36c8cd4a5fb1d541ff876307f60e0437352fb87fe0fec97a92f999a20c6c97bc38119a94bd61fe83ff06220c3c2e68015047d09861ff8401009a098296cc55525b14bce1e683f29047202c41144ed8ba610dc2768546a5e31dfc33f52458d324912325c0cf0c954bbe3a7875f0cfd4bb605d822903c94bae0d2870f0b094ba606880d300454b9e8f9840ca5cb063c37a8394a5c71b341a652e1845a4b7e1bf92d0a5bb0b3c912875121c54b6e1ed83c715cd4b660b186b50a554b5e4078818a5ab205c43c52d38886403a968c7812299451e0469146a59f16442c78bf6a59b0d8c0b086b706694b2e36b86db20e94b269638a050aa227f2963c5530aba3002962cb150aba26ea097c16f0a8d04ae097812b04314b0e26e853ea58308941e6877106ce102295fc3fd0332086292ac199075d494e0329254a1a7434c92952bd8b5648a40ca8022a4df0a7432a926ea57712fc5f252b98176044295bcc0f130a130c5f252b58cba038425c5201832e036c900522382ca488a959c1cf22094ac604692af8c2a0a72928c3e124a145ce0cc91a4a29706442c79172911321d444447c5843e1eac3e3914a8f7f172c2ee801308ee124a12ec0dd04ba0b3a074c7c50375039e0c783f5043e03a40dd80e701d61f2c3dc817e81d31f0c3df87b90f2e03a40bf528f8cba4a3a956c20f06994aae0328186a55317348bd52a78c3a0a7a951c13b043a06f294ec6f30e3d4a6e0c392998f762042944d211038109e694c81bc81f303e413c8bd0a50f00d4039524f82ce0d128dac2c9052a43a28cfd13f00e5451618491c0832b06540a781e0915f0c048a247f182ca1fc213cc279115d464e092830ea19705bc2a248afa53a2e1240dc2f505de29e23f8c5b707ea1af418087e186661d2e409874a84f309e44c247dd859e095412e838684f316ac60788ed04f20f740cc90e3233e4a6c91481e30e9a1d4405a814f075e2c5401186292196401430a829d0cf347041674279915e0d3c3b78bbd0dea2c543148679162a2ab41778bbd140a46d411192a9031608240cb87f1169e4a9c13c4679962a0bbc5de834f0b560fec5c28379140a2e8418081610fba30249438fe30fc2066c33c47e1962a2ef45a7828b24663e7233cc5ab24522c5417788ed254e19e48c947dd962a0bbc5de8193228a1fc440c881b169e203c44792a7249e0cca33cc19b0b56053c272928903c24a8c2c14279a44a090c13c87e10fba1f7c3d58815111a03ec33a86430cf14aa62d5922904714a260cd85ab029e13940f0847d0b05464e2dd91c10432464c3ac865723c2008c14f80550591464e16682cf233a09542c184dd02e122be2d58415229a0f7458a8bbd05de1bd48c988af169e4a24502528f81c20b3a944c41507ba4a3c9509288a3272ef458a84bd09864a9c5f28b4f23261fc40c98c08a51f2e149478aaca5132ef45c2928917414a9e25e84c323fa2f923f8c28b22e21fc41cb52a38906407a947c36b00c6442c71952898b560d541808fd3061e45040a78520a4471af419951fd896e46748de40f994c6261460780f917a1478623a81a30b0d477601a80732337006c0a9519388da4a9a07ccb8501f24a7245dd1e10375214e916884e81f303e4429858b0b22302494788530b2230242c580f90ede2ef437a84cf170a087c5de818f253612f423688bb169e031c324919b155a47748c9841506f24a245d051dd843e45341a78379140a2e8409d806502c203ec911817ea3272ef41fa874f0e9a10442c38581040e067c27184dd062a30041a485b71742059435e912e917711b48de80e10cba0b3c25d80590be210e426e85810b061c2c0d1829e90a703e494d885323262c547608629091240ba429c59d1812064437988bb162903e695185910b16087c60491dd23fa4a6c38781a517ca161c26180c90c8e117c24f885323261eb407c51dda5461644604821f0e262e145de818f0dea13148ee8be501924aac5d092a905ea0b8c55692a1169d4aae2dc83f506020e5440e81fb02c228128eec71323ba2d3c17192a987da3fea953c74d0ea2161c952c20921f94a8e262929b2036464c58a8ebd0c52122c80f47a981f61ea40de52a186f2453494fc74f0ea24a3245dc76f043e18a405188ba8f931f240df529d8d562fd294dc2ef16294a663e3881c8fe3205c3f848bb917606fa07ac189244603d294bc7b90f954a561718ac2a52700e405f52918412161a947d1fd099d) (q (ReplayFast.packedGroup 6 0x21543d984db02921bcc19383211a9e12746c9857b0902218c4328ca1101e20b40d7922325e627844f5837b277912769d68a011b8a4f6426985151b6a1a2c28d8cc7023a13e488f883110aa136c0c880cd0de620f401893ab183616f42d985bf27b6368c2438485194237640d780830e2e4dc424d8d7d2386338c21a8231007e1e1a24dc5290a4e127424d912ea7b74eb45008dc527b2146c66385151b6a047401884f9223e20ec3d98149064e353c41885ab097a4f6c21e8d7ca7b7085c2de82050b7e470c67193db194245ec01d917f0b920a148b0811527bb006405f53db8462117c04e808309221e1c9038041050a31929ecca011b8a4f5e2de8562a7774e6c6da51778b7a16ec8ad85191a6e0c846634a018ec215243a986e5277603324fdc5bd0b7e115421a804f18c9134e27c851b0a2a331c6da8031223e04748bb40cd819a134c663851313ed03364fd93ac8197032c066878689a74eb426989fb8b52281a269d3ab0b764e6c6da93d71402134c4fd53d7a75a16bc0ab53d5840a08349e9d391260a07829e8c615053e4efe0098240a75b37449df8cc7275a4f3e38c93911bb14f361cc83e6a75b4f349df8cc7272237646e885bb275a4ee40eb8ca11a420acc4e053cd9ba24eb42dd93b9040a08346b081e50e3a4c146ec89c1056234829dfc2051ba216ec9d693b9041a04d40f0851113ae0c8469b93052796376438c852113f54eb69df8dd10eb6085c3a98205041a4eb4663872f240e4c141428ca103c234840868c65036a03ac47853cb8b7a16ec9ca53c98b7a16ec2df8433086a174400c8476a78f0e641f253c5869a0e129e1c01108694f060098476a393472435853bfa77e353c4eb8327275a331a9dfc7530ec21b9c9deca072777275c3538a04a77326644ff8591140d4ede2b48dc4a76b453486e53b3a73234da9d8c6e70ad10aee06782baa75f18f426753ad8eb61d4c9c8872ea75716f44fe53a9821a133a9d3c63d0cfd45de8bb8144a5ab133434246fb8df64b5445753a597be12fc5ff53a38aa215744fe4c89991232829d0c04d00e94e7e09384f6a73b15545bf539b8b7a16ec9cb5399824a46229cbc12709e14e56211915aa7271b4c2b453918bba48fa9c7c04f086932262de85bf0882322422b8435009e308a9c6c70f034a0eba9c5c60726a91a3e34786f5060d1bbe3bd86eea713042c2675387871a0a7a9c2c04704991f8635b87e0a707171426d5381873246729bfd2eb08ed4df61cc829ea6f71c0c2c05379810602a29bbc56b26e61dfc3b45375833616229b9c56b0d86158a9b8c0830c0e119a8cbc609055a465a9b7c33704c9212638287308f1721243c5536d866e0c4a9b5c7b3029104be367812ea1e7020c30390f308cd1f5e12682fb0ff61f5a9b4d18f08494d9e08f869109b54d960068306a6c71824317536187762b2a9afc26104621d743aa83ff08021c6c3988b2920d209145b052f9860e201c3e852f582961ebc41b8424999f4be444d404384620214021800e98f3016c0114c758ade136a636d34f110618ba60fc3fd07fe0c3c18885cd0bae100400e82a10d1204649a68261183e31b48bd8c7518f20ae42898031064e0ffc20083fb163e333c5914c6da2f631b260fc3fd07fe0c442e692f522f6307c63f535d987e115c6af4c1f850a307c22b8c9ca6b720dc88f53598b5a28529abc6090c594d562129353a0d618b29a8c50108494d3e41c911ea69b0ff41ff9192a6970d741ba89c4a693140435753478db21aba98cc6090f1935e6041856f08d1310e16a82eb16750d66332860084c30d641308359263235e4621534585c60bdc4e34d7986b24c6422b84431af14d0e38c9106a6830d6c497518186b62ada3f6c60d0fda460299fc36306ea2b5299ec38f15c14cee4968ab505be2b2a99cc3fd07fe100498ac29b262a0a62130c28104c14cde40787caa66b29ac16f8a70a667076c0aa5331820e4a1a997c2f705c62cda996c8870d5d318636c8b84988731842208c42a657004400d815887070ffc1fd8382a6530204054532787fa1004992c61f01320a82991c85f10ed4c863048870a63f1834233497f8aaa25fa98ec5b9019e07ea98dc8fb06ba23f298cc3ff08024c5e2f8805904cd4c562e893138032099a988c52f261f013c21c530d810602b2985c52f0ac54be641c8424a2fb0ff41ff8ce582621a6c18b4ce197aa0d8c5c84cd98d0a122433f4b5787fa10045ab4cd595ea0d6c56e4cd187fa10049194ccf86ba0d6c6534ccda2fa0522653c14923921aba638c1d707c90d663b38755199a329c6688ce506b233641948ccf0562338433f866515a10d666668cd125ee0d643ae83fd0eaa0fec614c3e503ba1cba1accccf19a2339465383590ece08543aa820318e20acc97c832719aa0a14614810d19c219fc075866512754c265b882df164d4be666892f919aa333c67287670eaa0ffc1fd8ce10cfe19945ae8b7106b6276297ccc71199e33941ac8767042a1d54101828518520434670867f01d619944ad52f787fa0fec1f34cd187fa0fec66883e719a24c146388ca707fa080c10583fb19b2077c0d9832925ed334665392f919b20ca49828c71194e4be466c81b30406082c0ef83fb19a228d297cd30507fa080c10583fb0e5a4be2668d30507fa080c1058cd919a2077c51983b7142d4c162ee917a99a3) (ReplayFast.packedGroup 6 0x19946084461808a118435c847b2722113c65c46b9808a232c0228cfd08c21ae42298ca119da1a2c6638dac99db134c6778cf719da146c36991ae99df32841198609198e36b42809183106221c42f185e110c933b667b851b194233cc2dd8501230620dc44386ad0e261c6c2d881db19d91ae635c84d3008a11049e48cee8f971c6435646b9808a1f2c34488450d711f2e68a80450f96178c2f0845310c91f2e68987ca9a2b01149c986b89a2700bc30482ad046621cc43890690f3a20c4980859323051ae630482330af61ae46d885010d16343e8b491828af714342bd906b230534263548bfa99fb011423093c90882360266fc63d07dd15c6092815288c300bc2b884d5008a11846328cc708a6372a663c51b27ad31969c884d49837146c3724577884a4a0405644618eca1d4c310867f008a15c426a8ca108c215dc60d8d871a1619942808b06983732846328607010616ec41d88350f42337a2bbc46109aa15c415982b51a12076c6634461808a15c426a851b183615dc15984609837181c2298d8c8aef13e402285771a1619943d4d353230515de3b087530ae2135428d86e509f21d94310867f008a32842c5809d042e08142df938b0aee198c332805d2752343a2bbc08318364e2c418883b106a198c332883d0f422204689937108d24de405690f70aee032410f87a899bf2204056862f03521c4c2d84cdd8bc60104138824c998f055c26a4cb18c2a0a7a628c4570882113c6b5931918a1328628c939a98cb01143a985bd0ec2306c2b186e49837109422984f9235e4d446d644d589aa2fc6220804493f7198426744d589aa01122b8c0450ae2232e22084d599624c6422b8c2688531354214878691734a5c0c040cd8b36047c06648658b7a16fc66e91c31ae5218e01a8283274121162de85bb273d1f2e2298dbe8f23115c62f478f8b7a15a2379d3191aed1ae62de85bf0bc6178466f91c31aed1a3e30a86408b3715bc9b34571a72215c22bcc125062915c604e849288c3114c68a41af806e09020d6c2ad26024a0421240cd90b21e42042c78f108a4dc2022c04509f24eaa022c045019a02146a740cd819a37143a985bd0ec20d3c9d840cd808a00c4663802f19421d4c3b085490dca02146a786db170a0c949b586f2810b00ac632802f19420a148bf4045819a1d4c3b08425106e221c0d6857909a21a2c0228135023a021435686af02760ca423081af0a92147c3728bf488c3374429087190d1e295a0d7cd610e260334212883110aa13640b1883b0f42306c2d985bb0b7e166c2d88571035e07746c98ca101062f6c47280a708c2032c3c3887104461f2c21486b92459166e6e28d610e261e842de82050b5606bc6c9859b194245fc3e6c3ef25be15a22cdc5bf0106232c52a878708524eb46be45718aee064c6c984d308fe120467e8dd90fca3282042c579010a01120d7c4d308fe120467e8dd919420ab498040858b7a0334369868b084a20c442a811d09b215549db40458af21a2c2128837110e03342de8cc7035e1b4c02286b1279e37449ed939d1b8901160d78cc70af21a2c26881ad084a20dc435883110aa033460d875b0ea616f42d985bb0b7e0dbc35387cd1ba215bc2b88d9309a633f42cd81a9043a055c28e8549008a136460181190e5e18dc9e08152808b08cc0b186b509aa060c3da885b0f2e14b404280450f0d1f3635387cd03b6358418f8d37024a00f440fc5ab02b11f3606685bd02ae459c6e285550b52300a0d7ccc70af21a2c0d68425106e221c41d87a10d5a1abc9e78dd1035e376438d8d6103b6459c4fd8dc48de70c6c9d941af998e374437980cd0eca1d4c3b08621090a06bc0d4821d03220f648b381bd0dca1f1c45c871f0ede1a1460741af8916121423f8ca11b46364c04181af014d15e60d68425106e221c41881171076033460d85bd0b6616ec6da842322b634dc2bc8cc7024e13dc2e6923e8d1f4f546ec45798d1a1ecc190882f02361ac4357821d03221a3c18383050b2215e41e3816110c62194407881f0f9a4b340219236835b109441b888710761ecc4188117019a306c2de85bb17e236d4211915b1a6e08d43468d211ba245dc9c98cc7064220bc08d86af043a06b418285bd0b6616ec2df8bfd17c2059496c80cb10ba1f2a9c9c517273545de06687530ec216ec6e286e5181216f42dd93de9a4316f42dd842322b634dc3468837110e20ec3d980cd1a421c4c9c9851522ee371435793df8aaa2ff29c9c5bd0b76108c8ad8d37273616c466381a9105d34862de85bb0846456c69b868d0d6245dc6904bf1884a20dc443883110aa033434584d709b604746638bf11ba24e4c35686d30aaa37149edc51b235d4e4e6e88cc70ea61d842dd8bef1702146c35386e518112fc62128837110e13443458bf11bb2109441888550d16136c08e9391198d2fc62c5875b0ea616f42dd86210e321cbc5f886ad272614729ecd12b08494eee2e5829ea75b16f42df91c3086a338c01f8231001d45860279160a757144c28093bb198d4dae0eb8d60a63316f42df938e8f271e4c41b49fb93f610fc6be4d218b762fba500c5d3062515ee15693188a534dac41d4527803222f2269c5bb0b7e127604c861f08ed06be0778d20819b4eac9d6858b019a1c4c5008dc527b213e428d851509a6331c6da811d00621a2c88f88311076)))) (q (q (ReplayFast.packedGroup 6 0xac415788b11d3e3e5488f8ea9106209bc3e9939b19ba35f46f88047263a3bb2313d3530c4e09bc13b935105663aac7ca8ea28c4f1d643a8873127363b9433282b31566233c5418eab1d2e189c161911f1d4620c441985e310f6180434f88709dcb3b947a38fc1223e3e544188f8d0fa64e0a9cdc5cb0b920adc16a82d70cbe1324492538399ba35f4735804720fe4c7625491309f2b172c2e4931c941f2a841ed8a0e952745fc54993831f294e4e2fc8a78a7071d643a88731270609bc13b92d92216387a9c1d35314ee199422b910b26cd4d4e01e8238a5fb1c747474f9595263e541378277221638527caca770cca115c9a84a93a2fe4d4c2e585c90eb21d44881910b0e622a4c13b93670cca3e5497e8fcaa6cf37c4705802f0a26447c0d9832910761ecc3d0814b001a02b2549c75114ee29ec9b38a0b239629c41708a9314d603549b5c22902194d9e1ec8a6ca6a745fc3ac87510e62440c9a9866514ee2c6c13b910b1bca3bcc6fe802f08f2144c9c58e5ea6a729d413b9351a21639aa99ec11b19ed4cce19b886526dd4b961788af29de71c647334a6f94de3bcc97282b11f0d4c8658d8f9515a20f341ec8af321c6287a972cef325b63e1c96cc66525c93e5658d8ae725b20eec8e58af29f0f0a1422b8e809de70a1422b8e6094df45fc5378f8705620abc7794f879dbe0acc8444a6f94de1d643a8932104de3e547c386650e624b92990ca770cca422411c8a6d007a0ca47ac4a6f8b9617245378fbd263b0b0c131931980320a72537c5cb0b921d643a892fd1f961cc453752fda6de48de00882389f971d641d583ad0586025414e4a6f8b961d449298a6f246e411c7e5927985860a6a823c41b23964b6417a822d121224c41e3893e9f973f2c3328b1b15ce0eec5794fcba08e3f2c1c7927915cd48de13b910b1cc129be53b8a7b14de48dc33291cb21120eec53852e58e362c6a96dc7590ea21cc296cca1f25b62c6a93cc66505e64cf482352538b9a172419b936f00360c5a7decfbd05620a8c7e54fbda1120a9c7de5237941629dc53d8a6f0cca0f1c84450d381762a4c8e58a9d123e0bbc53840cd846a03323eec0dd0fb922fe30b88be8b3713ec2cd4d5b80aa434a63ac22324a515362a68d5a89ff13fc63a46ef87fa1bba916c3f9263948a615592fca42b16ac91451ed8b5247b2148c2ad052148363c1914c9b4705ac6d14d1589923452901c3c725c9201628b8804a35f168c90147ff84661ffa230c13508c1439e2dd90e699c7330c6714f939f920ae47c951ad83fa0824089517787de06641d85169802e277a148c0810c120a428b0c03d2665056e882815aa2b700d40ac50cb8d9e432a737c5a11cdd448635b8332a0d3023404482cc9cdf13746ecc19b0b0937563af87590d3a277a6dfc7071b7d374602b84349b97114421e8e6e9b8b081c0ff81e09b7f066c27485a50b0913b600d816909d936e66dc84c1098a2f8a6dcc975097e260a6dac5ab0b4a13d26d8c5e9086d36b63b3875f0b7a05b42a28da780a608626d1c2590695364e5fb8559140d363611480d30431361e28685131ecd35de6bc8d769b030a1403b4d7988a235e26bec5e3049935e622b8443214135de6bb8e7f088239b26bbc44f087a39ca6b5c5bf01ae08626b3c2250305358620f85f122a1166e2b7859b0b32215e434885693d335846b38b6d027627a26b3c143027a27426b0c997146a05045254d5b940a153c6004d4fa60a1a0232ac6550bb534fe314876f0ce918b69b88607092e27ec3164d37811a0a7a696c7510eb21cba690c7790dc9345611492789a2708ac20c4d0585da0bdc49c4cfd84fe481a67bc68d060931d608e8c7499e7215426c4cef83ae02349494cdb80664482665c39907d9331e2b793831af101d614280749987110436ec6dd198d30ae1f087328dbb4c6466d86dd0b920a048f746dd8ea61d8461586dd1996330c26a86e719db0c9c6304cd78a0a1aba615d16119b60134109876105fe30ac1a4828104c930ae8b08cd690cb006c18946dd8b7a16fc43245e18bc2178c36e85df0b7a16fc22b84331856335e66d828519a700dc9d04ccba632336c141804d26dd1b7636e84d490cb34b48e18cd28dbb332c2f085e310ca330c0bd87610ea61bb436e8a0499971d4c2de87612761331e22b8c2b8b7a16fc62391c31855330e2de85bf1a7e470c66b4cb9850646b2655c7130c8212243424ca5811a0a7235cc5bb0b7e023c23b44d589aa118635c8461090e01145f88ca5089e35aa652c5bd0b7e10cc64dc5c9247d11862308c8898cb076c0ab479184664c8235cc75b0ea6319439786b918ca11843c88cb9193632943a98205083632aa652c7650eb6085c10681d722f645fc88182cf07de0fb42e585cd06f24624870801d2419326e64d8719194932e63a98205229a32ae65c87190e3a32946558d669973326c6ea871b1ab632ae0eb83ee9943049490a923e8f231ae463284610f21232e0c18845a3be10223c8c7650ea619fc02287610f221b9c4228d050db2304a422c2050ea6453460886651aa61b6458e82ed17b11e4601e9103247e08e42e68285108a1e4410b8765059e16ec60688cb182219943368ca5169611f46d34c0d88ae30da5a5cd970ade36e2465cb11181a0b5c5a546b99986319466587190eb61d4c3978ccb008a1d943a98cab0cfe) (q (ReplayFast.packedGroup 6 0x41ac8834b3fa10e39a40158f8b008208c438c9095167e121c60d82751dc6172c2e484790992420c32f808326f20b143cd810d0f0e08a408c815298371c6484a87510ebe24b435586a704ea24dc60d893c967f3efc23c848721063b8c3ff918b26f1233e3349087005608c41348af71596188c38c86a30d561a9c212909515ea20c441d848706fa21c43fe8ee315aa091407582f89107220c15982b122fe3b8a441d3530b962cfc4678e8711060bcc9ce4e879e8a00c42898e87163629dc9c58b070e320bc416c9083212a2b0432e84811dc6460c41d859d0f4211dc03d80a89d0f19a417b82f304ea29ea59fc751083608b459f871b141e2c6a59fc751083608b459f8fbf1f2a3e2c11c917f006e3b8c734826d1d0d2cfe9a98f45223e20ec3d08031047245fc01b8ee31cd203ac9944a0f94f60bd449f48cf95e62bdc538866905ea1c6c13acf45210e1c64018911f212a20ec24384790f423b8c9bc908284d7000484c82750ea2105c3ac87310b9e1d9c3b29075064a10141358acb119e2dd415782a305de0b5c1e283db1df63f444aa8b3f16c628d404682c304520b140cc828704320eb409490de84d741d42028751082e1d643989217055e0a8c77d8fd11f2a3e6c13590d3141d485e83a84050ebe1d443738af514e22a4e1bb89b684eb000484c8a9304e9411e3ac87510836472c1bc81fd045a02fc90b83aca0871adc33786df114622327c6c48702193e0606a82c89de72bd4747c6a715952a4e3ac87510e6208dc54982af0546233c77d8fd105da0bbc747841b239608b403c4e8f9d1e2dd44b983d50176294a747c3db07ae28d405d895495270a14748823704fe17343b387590eca1d445498e8f25b23e0417082f71f1a410c1628ef315a624fc1e58329063e288c7b5904b033208a4870833904313bce1e683d3125a3bcc05d8a16a0870ebc10482c89f1b2ad41e68ac49d1f1d4420d91cb045a3a3c03c8efb01d624fc48483d912593a3e10081fd1f361d643a882c91fa20ebc15c8e8f15720f045624f8195ee2b2c194831f0d4e3dac8258af506fa438213ac001213209d4157917f1df509d600082752131189e447866e84eb1d643a8873126a63dac1948ad111060bcc13a8f9b04da442c748427591061d447ca86271fa2494c8238ae1071e412a000cf8d0002410c3ac87510e621d7c3a886e70cca105c13a8f8127434e841b4836714114e865c2837513b13e065ea8b7106de27b213ac2750ebe1d4437382a705620acc33284170b963b347d8808d053a0b0c1438bd705d64e844c58107089e41325ebcbd717aa1a9c5b842758ebe1d443738665082e3e0413a8a9d15620dd44d54f81854e0ac415986651d9a3ec47ca8f8104de2acc9d0c719089e4144243904ca73b2b441e68b1aa7370b7c56050438cca1d443ac875f0e621b9c58d8b190cca1a9c5684f8d9f1a00043af87510dce1d6439884172086233c17692fd07ae17e45ec4b3f96460f5c59f4c61864a3182821c75f0ea21b9c20b85cf0b9a1d6482a86d904ea2a7c11b8b8506360c9c8218f47024a15e41898da3004606841d7829526ce4e0e5ea82d316a54d9e17682d716792a7e55882ed153d3e36000875f0ea21b9c3ac8731082e3e3454992fd26420f349a8c5f916394c862fc8af4a63b0b0c32f52fd8bf22e1296cce8f1f973f2c1e683b515d53f2e57083c115ed3e3682a86d915ea2e141b389be819b020c0664ef383d20354565810d07a608a450b4ee583fa08240864edd86723a8e09483129d1f2b4c56483bb078e2b2c8e58a169d0f03ac48c4d7d8452077a537c4411db5220e3a88a7b14da0f341ec8a712396282a3ecc04f086d000622780008e6b1a3434fc11b060d189e2e685cb0eb23e547e583af066e04b4189400194de189c39a869f05660ac4153826904fe0a143ec848700011f6622b8de4800311f475186650b96115c72f8e671de638942868607011a18ac14e887d11060adc3e988390002109234fca6f0e6a189c3ac8751050a1cc434f82af119e299c24387d894cf115c6f848cf919e0f5c1e883db1476472c5b848cf97120f541e48a6723962f5a3ecc2850d3e0a8c13f826905ae233c2e685cb08ae4bf47178e8f0a1a023414e865d1afa1f6c3ec8839110e447c705844108a617e473a8e8b0d5a20143458e869afb35f401f80471b6239d23ebc65d1b611cd631387d70e6a1994549c7590ea21cc499047358e6a2a4c3eb4ea98992197a549c2690eb21d4413f82850e622a4c23c88cf08ae4d9c6f88e7b005e020c76e883b1d521e8458d8ad107b202b276ec5cd230613e42808e8702ae049c6da4ea9906220ec3e987a101520b8c6be803f008e39d466ec4a91b612a4e13485cb0b92124c252865f056e233c2f184570b9a4d9c6f892fd1d1e2b4c286831f2306393c41890e10fa60cb412547358fae1d643a884870e6a4b643ac8751090e1cd43eb85cd050a00ec990848708ae4bf45698329063e382c727812521c20de457b815305ee02ec49f48cf88ae387a3ebccdd119e199413487590ea209fc142873115a22c6c54984791d46178c3eb8de51cbe1aac017938a8faf172c2e480411d5203ac49d87d709920adc32f4ea99dba00ac355938a9d47115c70a4cdd8eb21d442438735119e199458d82851527115c77948cf850a1a7e22b8e6a8c4f2a4c8bf93530c4e) (ReplayFast.packedGroup 6 0x3dac07c87731f2a412c190892d0c1603cc31388a69f2b0c4418983dd1d1d182e4d98ac702f202aa07cc60b170a197407c4f87925a0bdc5654ecb8eb21d4435388d5208d306e9c9865d099e36e485c4bd7926e0bdc5774aff8b924d4c11c917f1ed6004401b8efb1d2203ac57f8ee5015e08b411483e516223e6c1368a74962317243ac8f9526de0ec257fc919125a09b41908f9b26de412a057c0af15fb083c0864aeba29e0454574c0d70cbd09ae1358b128dfb03547c081151a6e0e640ff93c484d709ac37e42c78eb21d4412982c711ab121c3974873845a453237ec75f0ea21b9c36ac5f916291a8622b8e5a8cd724f45c2860b137e094c56e83551cb603ac76c44ad95ea127e17b893c858f0b0c3ac87650ea21d7c1f383ef0332074c9ce82c684d700042e585c904d60a145eb840f1f0e127c0f48111021a12b432f449f84d60de41bf840f050a0d3c588849f0bf2182e94a893c893f197497e80f90daa1b5c35486a10d4e127c49f85a9126d127e2fa866b0cda190c24f85a91609127e2e68b0b11aa2bfc56f89c115d616ac2dc80c907ee0584111838d144604ec0c187b5109a1e5c43a849f0322182c37e887281f3100c1d9893d137e2b7457e80f902c216e41f183df1442306c5744b1184d60de41bf840f08060a141a783b31a5a03e45888e4f0d4e2b14171893e9c9f2ad4171892c96230ecc2018d2d01f219b42e687590c86197487a86a70dae24fc57f8adf138216e406483f702c2088c57583dd144604ec0c187b5109a1e5c24f818b0322117c2c38b1095d72b7c1888aeb0602393c0758eca81f303e458e50f5a1ea2b4a7c3c00104d62f5c1bf840f08060a142e585c91f0e4ecc9db865f01ae121c08a53b7890e453a9d9c26b06fe103c11b828504fe172c2e48d2d2642197c9a8c0d709920452990c40f0b9e17342e587670eb21d947c080d5229e34dc046839f04320f7434390eb08fa15a42c3852309de3d6c944cacd16161a9c5844f8784d619b41d98f871a5a4d4487ac5f901f13bce0eb90f49d1f007405f4bd7800209ac142827f0ebe3a3c5eb8ef3251246167c080d5021a0e140ff8229278e0d32779c7590ea23a7c17b892d127a1a9c35490471c1624da74fc7590ea22b2c57a86a70d52411c5778e0b8b521cba5ebc26b050a0d3c2e585c90eb21d443af837d0dca2f5c705865f01ae043411483ef0e5e459c9d982e115e1382e2a4866b07660354086821b04522bc420488270f722b3c50e89bb15b204ec0b08d6697af1d7c3a886e50b921d649c9865d17ae411c3978e0b1a0a24ca705c2f7159626dc2d79167143204ec70580eb1d3d3a3e000826b046e09fc3368ef31d1e4614944d28905c24c82944c5f91585494e1f383ef0162494a8c2c5cf0b961d643b287511f02035469b808d24a646141f7525383a64afc87483849d1f09ac1d992530e260fbc0e98e8f125a1a9c49e4e8f85ee3a3c07c4ef3813a00041358285069e0ecc2e585c90eb21d443af837d0dca1524779865f27264ea4397858b03ba459c9d982e115962b544db8a1902c204ec10e9288a76728544d88ab5275b04ec9d5c4571c154ea62e685cb0ece1d641f383ef0332074c6b580b1053a4e7675183b0a7274e4c17182e112654e4e55d82f712553bce000826b0cda3bcc9298f871a5a4b6605d83eea4a719b43ac8751208e46163978f87890e3e1a823caf7206f0bdc49f4ef384d60a1432e875f0ea21b942e4871307de02ec5eb4e87825613da5ebcbd70abe133c2198d7697af2f5c17b892d0d5624da5ebcacb0d562bba135c5c926a645fc11c8011006e09ac2078e8704c609d45eb4e879d0e17249a9917f0472004401b826b03d24e4c17a85fb12793a1e2e493530472004401b826b06f6099413a8a74983704ec0734bd78b96172432f8a6b05c62464441c0d7021909d613b918484d709ac1798a7484d729c456582771c164614190936f1c9d0006000826b110609d415382b105661d4420b85cb0eb21d7c39886e720a63b8c7df808d053a0b0c60d93a117ad306e15882b31dc6105c33482ed05de18a4823908712e6041c1434275800209ac44182748c47094c1a542758ea21d643af87310dce306c3af87510dce105c2e7875904ea188c7438af7080a0b8417b8ad325b22b1449f83cb06520c7c5118f37206e495409282c3052a437c14346238ea21d7c373871b04eb105c829827515ee2c741b48ad284eb19a42e6862304ea0bdc7794275a10e1c6484a84871dc611e48418083005e09d49bc879b0f4220f441d8469230615b427c85012362423290bc1411435462e17a8908815f172c2e487671dca04346b580d50cbd02ae35b86de800702bc00180aaa2cb0bac1738a9ca08f0bb4177862905d224a48b28aa09d0f29ec50782f322ca2bda467c8cf12660bcc48c48cf85ea0bdc53848838eb21d4439885cd0b96220c14288cf05660ac41538ee31cd23efc0468d37208e3a1c60882b105663b8c38c9095090e434e22890869d0f0bb43148bd2919f1d643a88731119e1c6c58b4b3f845202ec08648cf91060a143a88e69119e0dfc20d822d167e306e58d8ad10d4e2c6259fc02b0cd2421c59f893f01d63a1c7714b3f8cd2421c38c8c1b212a03ac2438ee2919f2c4c44182851cd209fc7c582370cd2233c17082f7167e2c5a743c487212a11f42869083084a))) (q (ReplayFast.packedGroup 6 0x188c57f44a5899e41921f1c23922fe206c00a803d006e19ac5078a7b123223d4484836d02763cda07cc0f104d619a4139800101f2039425683e3046e182c4d984a50cce1d643a890651dae1aa431744a5894a199e1b489b6894b172c2e49065020e129472c865f0952110c82d460b81ca19a43ac8751159e0dbc83286a90c163b5c317c02f230620ec3d0800326f206a482f83ef08f21cba305c36f0d4e1aa433490650eb21d4408484a502022bc445382e11e6e2af4562813b26b21cba1f1c23922fe235401e80370cd6035408683e306de3cdc09d90b8895b1d7c3a886e7162912962e68107058e0a1a1f1c99f05e626da07cc75f0ea21b9c3ac84ad17ae3e1a078c26b04e6000430580f901e105d63b3876506260c441cd8129043103e6535828506fe08dc13f840f015e172c2e493510cbe3e0469b83df276e4c82078ca6b06f20dfc2078237050a0d3c07c80f10cd239fc2e68acf0d521a9c0ba8def230620dc41a886b1102441c3178e790c1238b404c8479117e3a342b6859482eb3bcc7ca8ec881e303c44dd41738d521a9c4dc91ed138103c61a7840f14d60dfc1bc80f9080608dc13486670cd217342e585c9159e05d407881730cbe157424b8ef5216a129435390f3215d05ce15b855d1dea03ac354918305f21fec41a40f1918622a445087bb101605cc35388c701e2087448483e3127d231e2a4913d030505ce0b9813b118e03ac4978909142a4482463c13518f21a9c190831122420f7c56f41758b9a3bcc7ca8175118e3a7c2ae89349d3f199c2a488c3115222843dd880b1d3e0b8c4978161208f448419081829d3f019449548c782ea190c15b865d08aa231c49a417581e205d410e892f1e4e242450ac30107ba24c249acf6306424122463c4030cce19a42a488c311521eec4208065118e24bc17c893502c222b43fb818300821f4c0148137049a032c2f384a09187152436f86b700ca24ba305c00104d609cc5358237050a09fc334860b1cfe285446186d327663a7c17090470dfa2afa823c5cb0b921d7c8c28ea89d3f1a9c35487590ea22bbc8f68af691870d3c33383b30ea21d7c9ce86e506fa2bc44dd8549044a1024413913d118528563348a151cfd2f5e35486a717ae47b48234a15a4fa4e4a305c00104d609cc5358237050a09fc3af90f50da63a7c30589b705c24bf44d8460b9d3e0004135827314d609fc142823721ea1b4c9d9834f0cce0ecc3af8af105c20894204882b0f8e182c8c28abe8c170ecc2e785cb0b921d643b28751013a1bf432f80d724a61cbc2c581dd0c1628529e3c08d05914f062d58522a7671d7c7c38acb05c24bf455a50f594d608dc142827f0cce3a7c567939d21ea26ea9cec75f15ea0b8456192fd8dfa461287ac34f07661d443af86e506fa152457882250812209c3dc880f227a43d40c1513d82c22b6287ac75f0ea21b940a0832115b22c14911855f161942e61148a1ca167109c2964e9f9d3e3b2e4db82f711e93a7e032893894d717349a9823922fe004400a80370cd629ac2078e9f015e3b2c507ce090d4e0c845078e4d20970f7c18a4ecba2fe08e401b80af0cd600542e68a7b11ea17348bf8239002a00dc3358a7b015e01a448c4a7b85ea03ac63c86a7062a0f7c53d4e9f8cd6173420780af10360dec1898e9f1d9339341908e089037206c49e4e9f8b9a1724132831318f203ac48c826d1e020c847bf4c799d3a0c847644a6b847200dc00a801122fe1d7c46783811dca02bc0ff822907ca2c441a687891f02235646a82e105e629aa46aca7105ba2aea335ca6d05e60b7417a8acb156a07a449646278bfe29da139c27304d5182e09d81c084e71994589426b80021d443af826b0c161b9c83a827316322b441b789bc84e7182c83a875f0ea21b9c2e785cd0b96172413982370c4e21cc335831b064e412c7b581250af24ba41898789073644f46d1928b02a6008c32f822901361294089466b970a2b2c1ba89b28c4f1d7c3a886e704e608dc83a85cd0c4e3bec46a914d03fe31e41a582810cd6094c7488e4f01d60dbc47a4c7995fe0c6c193904b21c23daa57fcb8513660d8c56348d59f0e12b41b48e9e8c4f41d43af87510dce189c8a6822b1de602fc03c8f6b011e3f4419380310a261094859892d10620b8c87c87fe8c4f4e4c7c384ad0cba0da47658aed1266130c85c4273a0ea08e401e80371ed63a44193827314d9182e5898aff050a3a4413f85cb0b92182c313840f015e2bac2e585c90ece1d940808443215612a421b865f0032015c7c091292449189e3058aff046e0a1413f834f0766173c2e585c90eb21d44321875f11aa3b9408880af097a07fc10082290c4e0fbc1f2872f183646141c2865f069a0c2425284a90732026c63c4c1b850a3a442e685c90ea21d7c372837d22ce306a46ac60b15fe0a14748827f046e172c2e490f50dfa197c264845121711bf62e785cb0eb21d943a8875f01aa1bf446a9252a1eb0d3c1be8451076617342e48643217204240808627114e306e7b583212096110c18990ab003612a421b48a78ece1d940eb86868c4f2b2c4d98777044a19bc8f184088c172bfc1428e91046e0ecc2e687590ea2182c77d80eb125a189c1bf893d0d521a9c49b8e0b127d189e4998777069e190c47a8225081220a444784510cdd182e1a786431836103c1bf83791de6) (q (ReplayFast.packedGroup 6 0x2bfe317825305862bfc3358b5d1c460bac1a889629c472f541ab8b9096bb388c76c82a51f712bfe3ac875105da0bbc4aa89710d4e1aa457f8972953f1d443af86e7153e2d747c28f958d420acc756cde308ae3b5a711c2b3054e3ab25aec2ed05d22a6a163c1c101e20004163917f050e1d44439914d045607f42e685cb0eb21d7c01d86e7233e2d742438d2d07da0ec47ca825326422c9c56f93511c460b541b78988a6430bbc16b894a96bb1d448a6822b10e600ec05f801d0032208c3af86e7050e07fc2e685c90ece2d7445e831507be4c8456f935105aa262c3538988a6a32d4c3538b54a6430bbc16b8aeb2087242c47b813b12812d763a8914d045621cc01d80bf0032172432e904292d325a45c28b5d06c627624b4c96906de0d5c4f14969974a0d5450442c7838203c400082c722fd18be31782ed05de0b5c4a242c78ebe1d4437382870b9a172c2e49321058e197c4b484c90c5d25a62e585c90cbe0bb417782d7099225a297ed2fd26b242ba97ec2ed05ae4bf2990c75f0ea21b9c14385cb26424d441298ca5215e388c9acd35905a60da45a9535993da0dbc5ea53518ebe1d4437385cb13b64d446528e22a6a31d7c3a886e713b60b0c711532185da0b5c86c89db04a64bf69b389c706de2c8a86cd0d920ce19948324f859f0a0b941bb89ec9f0b26ac1ba8a9c9c273e1472c826f1c253e1613b826d1f092a7e54f82e505d22f52711c6a1054e3edc22b8e228d431a8483a41c1a296070293ec7fb1a6d2ba65748112a44308949105253a1d60a541f3521196aa0b544c551b58ece1d9432e8173271244fa461c08b1185467e69b83dd00f146168928033118644943b38765006621448cf5165832e06841f64f598096151a60dcc1b05de0b5c174891a914b3d6445282ed05de247a8a5c285221545162d1872ea08f411c17682d705d229f289ec1a5076144be02c8262a2271adc8898c74a2531d643a886a90d4e25e48f6898aa1eb03649e343e38eea08941f150d59406156c5f94d098d4e3422754d0d51d1105ce104817305913a7e0d2819b07d9306e60d892505a2253260dc2d505ce2a0a593c90305aa272a56fc95b05aa2c9a53dc0570a6e10e250ac39b06291fee3fd820f23691fee3b387650ebe08648a2834c8cd72dc4311c2eb12b5070650a800101e2172c2e48a7b04fe08dc311866b0382103c1bf8ea9015e040445385cf0b961d9c3b28f811a6e02349db83df073e08643fd852317062fcc3558c10838319ac00080f1142a29ec13f86230b9617240e08ea88dfb0ec461441c194f609fc311834f07661d643a8875f15be3a7c1f7837d0dca1cbc5c1854922ce162c24380af043607041598c1b14c24eb4501466b800203c450a8a7b04fe188c37e840f0cd51bf600080f1142a29ec13f8623046e1bf485bcbcf05a62d32857cb7105a62c9a37ec111013a0d3c1d987590ea21d7c06a86fd15be04541be86e507de086c2a4872f0b1607065018b83179e29845cf813b038205843e187b91acd188e31184cf0cba310e4c182d5169918be621896f05a62532311c5c92092103c4c182d5169a35dc305c60b0c4618ba824c98316230bac5e74a7b8b921d7c11c917f002229ec0578ee503fe0804116822907020f94588834d07320b24823caab05ca0b4459d4a7ba08e24941688a7b1299411e16a82e714f62a0a821c4371aed3d668b288a512493b262ce84dd0a392f5e3dc880f208d18be32e87670eca10ec8ac80190c5d2bfe8f6896a95d72bfc5754a15800203c450a823704fe2f5c764840f06f23d642e6866b015e04040ba85cb0b923aa433580af0202229c2e785cb0b921d9c3b28f81276e34dc1cf829504321fec875860b0a46410c824854d8a9a4e8c5fa5049a1aa24d2821cb850bf24e8c8214f598b923d62821d1951d113d6616b82ef129619742678d770866188c3054ef3a16a199485b460b8cba182a311c65d0ece1d9429b8db1003203743114ec997ae00040788a1505ae0bbc176896916723a7e11b827f0ebe4bf24b4c955128a25c432e86a712e625c447e855d12d212fc2fc87590ea2133c85a91ed0ad52f5e00080f1142a08dc13f82ed069e0dfc1be89eb000203c417682ef05ae25b459c875f0ea21b942a483b30b9e1d9c3ac876501aa3e0456f83ef07ca1cbc1cf829523da158c875821904362dbc4f485a3171e29345e18bcd02c248448a54aff8cda19a47b54aeb9eb219947ab4adf845202ec0574a1585d20b5c17782ed047200448bf85c9142a103c057891b14f7197421b8a6b899e35da50ac239002a00448bf85cd0b921d643a8875f123e29f4057865d03fe08a421b838b07de1b9439791ed0b46158c27a8546941f1db435b8161225d270600893dc925f059c18a490986de29b2463c5551619230e0e480be904700e477947fb8ad202e4875466b8b9617245754667a0d61092317c0570c47489489482c88c1736c4219801901ba36b4912839f059112b627c8156894b12a402c843687c74b34411840884e70d744da426b8ee6410a0b9c39f012a489207cc39f053d03c6589827304d600042e687510ebe19a407886e701f2453443981ff04560f8c11b8b15094a12b43ac875102e512b61b790650d521a9c2568ed7230620d4440910720be11e46968b16895b3bcc2438f371a5a04ec51144a58cd21d7c727865d094a) (ReplayFast.packedGroup 6 0x259c9ef83ac909b0004329894b03e700044a2884c81eb03d41ea813b03e607dc45d53eb965a0c0459a484d909a0b5400086531392000442682d50ca2194c5928b4100ca4cd40648b4f0aba0dbc07a8a2d22da1a9c5a840f58446028c09d80f4a66b4ecc9f4484d800221344a2c4bd0c761a02426c9bb128a4fa4567884d27662c52426c3f9000219443a88643109a438c8b6822b229a0de43f0c36f0fc121362ae836f0da6019406380010ca21d643a8864315f6287409d81850f6a213425086a7162e47b40ab856b08823d8a3f0cb170eda2bec5728ad90b721bd418081610fc125160008653157d24ae99a93eb12560b941688944925724cc16c892aa7d74cd448c891b05a6247a99ad33505ce0bc416d8abaa66b4cd417582d514f94fa600093e927d60b9c168865312954fbe22b8fc8a7db05bc1a653eb80024fa4491865305aa2a029f4c0010ca6485e90b8a74a7cf18ec000521792720b6c55f4a1fa1ea4892509ca1f14252ace55982e71315296690b8a591475485e09d813d16f529660a08a58942f4f9c90b8a16a7cf04ec09e8acca7cb2c541b18ad8a7c71adc1fb87510c86438c8b68bbb18221d2e18086f50eda1d2c89053e1a2da4f7237dc6b70ee60ecc37d896727bf0f7c9eec6a7130d1bee1fb86fa9887310c58953db85ae0bbc4a053cf86f61b9a50fca1f05ce24527c2c81b05d23e12558cab105ce2622305c0af0c15229645287d6a78f245416a8a2e9bd337a422b8ef0a76f2b3c3538b16a7671d443af837f0dcd4eb616b82ef129d4eae16b82ef12854ea69d482ef05c62afa9d4c94b05ae24e28ffc22923fd4e8e9d189ec90a7214c25053a385d6240a9d0c55d181d2e961ba835b17494e765f18bff2737058c97e9137a26e061a9c9c16909e909ae5c7836304d53f0e2208fc2a5fb15740b192fca713081c1a6538582c244829b3c2ff22414d668ef8d66a5fb109c972c6b50a5946560b081829177087445d81829d53443c3584af383ee128249dd1951d5122b62fc855d11592356317939312764e6c57947c98f92411c46a8af305b22b0295bc3d5149d00062ee8000a52f26dc4d882e11379271e94b82d705da271a94bc9ed05a6272a93ed10502e109ae5e8826b171d494e25f8bc0a44f02e487451c3a52e060a422c22502760f2c4228184a36b04b410c518b897e2bea8c2c6b702c244528b7c36706b62b1a8acc56b09ba15a2894caf121ab0b8455f50b78bce10aa855c1a5033a13d2776c16f06953ac66ef8eb108963aca6f8c51b18c922b63b988ac96bb37c422b8efa91f723ec77d4ae99df637c42258eec94ef3a4422190aa942b3f4422b8e2e9417179c9c249538aba22b2463c8c71629241e0968a148f93411c46a8a7683d706443e4929c831304ec0bf4185831207ac0c248fb88823bb20f8c1f103791f5e3eb8a8e919f4eac7b548a595a20b9c4ad47d794da0bbc48e45278a4e0ba48c54527920e0bbc50541c1914a233c53b92e5127505d68e19159059103c621b80dd059102be89780590fad000600080f1038202bc4a9852702e91fee2c485b08a4f1d448a681ff10e6172c3af82810dce0d2c293866b16ba23ec89287fb099d23ee5ae85cb21b243548da875f0ea21b9c32e92b7170644a4077844f1dad1fee32e829c8cd723ec17789688a4f1d44439918482eb254c05781c101e200040ba87510ebe00dc14086e70cd601b4574852713b64bf40b987fa8a4f040c0858527162342dc17682d71671149e5ae875f0ea21b9c3b3876502e60864588801f0a4e2f441768c0e9623173c3ac87510ad615a48f6925295d31d7c3a886e715d207fc9138b1095d3172c2e4916f15d12c465ae875f0ea21b9c2e5875903fe08a41f7872f162219748dac29d01321242588d0d90b9210dc497801f0a8a149c93e492f8ad615a428a85468cd71d7c3a886e7050200dc31781730ff6388c33591b500e51fee2e785cd0ebe21b41a587fb125e0d1a335d0d921aa1d7c3a886e70cd618bc32e8b1122524ada86aced10566419a711d0d50cd64e8471150d585da0bbc453895f06ae25520bac953015e07040ba8000953f0bb4177896a914f0bb4177897082eb00cc2e785cb0b920a048c2806d020e03fc08288a70cbe05d40e4808b07ca1bf60ce90de82eb173c2e487670eca08640ba816f21d210e404784b482eb172c65285cd0eb21d449d481750df9229e07f81050066229c083875f0ea21b9c2e785c90ece1d9432e81731f02182c10c8a9f011a276c86f90eb21b204ac93e8569003e147c86a535183ba0fba93ecbe9180a109c82d844f20ad2a7e2e785cb24fa4a2a4a9d10b015d149e96586d705663b5a163c775244102be0e080f100021d4416380af229a21cc0ff8a9f050e1d443af86e70a4e2d744a9896904a62c9c56f836f24f32d4c16a898892a70bbc16b88fb04a6253c4a0836f11ed23ee93c895311f20d5c47d495386c60dbc4a9527992ca2e141aa89048a4f172c2e487670ebe0b0c2939278953f2a7c0574f85924e0bbc5584a9f8ea221cc3af86e7153e3e144c182e715553e1635082b30cca3b5a54fca9f1f0a0b9c4d58ab106de2a3a7c2c92513122bfe1bb8902953f0bbc174892711e60dbc48e40af953e0a1c2e585c90ece1d443af86e715fe02bc0ff822907ca3e1497e8b5d0a4f0e64293829c9f0b094c16189db16b9))))) (q (q (q (ReplayFast.packedGroup 6 0xba445245278a4e284a0f9cf85156106ee55982e905de24a2030c1f30376500c32786510c9a018400087510c861d7c9d9887513762bec55f940b15e2089406788cb159e1b943738433161a0d9c2a4837d02c62b642958853030e12f46bc4875800207cc0dd940327661d443af9425284e1bb44dd85630c9e19443268875284245bc578542793764ecc1a7837d28432bc45678b0515b208940a0855902c2060c3dc88272582508458b5169a2d20902a12c06103e6500c9d9884c90eb1d7c6d1884302de36c40658546894b17a425241bb83762c4a378c5d30bae197a1f9caef157a0b7c49b41f1827a08941e9859307e6209c41587b90f8e07c20c6c6b702c20fe43b6821d10161e5c43a92cd2242063437841f3962a07cc0dd93b728422c4aa11c59f2291508626690fea83f16bc31e8d2c9c171d643a88e0aa83b083c08a5417943208ea0cac0bb0b56044408991ad032a078401a92e8a42f083c0894e0b8c7a382a894c75115872864a0148d3899a04420f9c06103e62132463cac315e907ce0f98b148fc30efc07341f3a252018449c89bb242e07cc5678751229a08ac50e8417076607fc0dd8b130ca22bec2dc836f02761f8456c8161118d1f860dd8b130ca22bec2dc800111a6277c327864d0ebe368c1a480cb06162b94073816313722c320f9c061157e0fe40dd8b130ca226ec3a8864306f22b3c0f9916d21c61f820f9c37915b21adc4dd8161159e0d3c0dd8b130ca22bec2dc800111a6277c0308abf018e0fe41118a1d027607cc1d988c781ce2b941ef93b683e726ec0b087590ea21d7c20d81fd03fe07cc3da81830a92505c46341f390161e5c199818f05fe07caa0bc4df0a85488e0fe841aa253505c58a50ff8c7a1a020ddc9bb00c206ec89449b9886e04ba441c7670eca043405b81c9016243fa0ddc061037626e497090b88377018489481bb162a45b49db41bb962a1d444dc822d08360ecc439834f2446018455f8a1d15b22b3c10e816102764edc1ef8ae5031e0c0489088110f8e1eec91681bb02fe2bec04e805d1105506e01c8152a833183c3205417960a1aa4567522380c2488c89454098c32329299fc7590ea216a439941f183e2060a911c9b900c21d4450c90b884f3480c1e3818f04f142e653a82dd157d341656582e1156928661bc88728cab196432a49b980c24ea2498c2e31261232e3af941680c301843298b1286070d9c18148b587b22862436cf650cca3d8a430c4e31bb120b632e875f233213b486f4813902626fc2ac8b08902715742ab89b882cb05948594303844a232a030d4030cae196c32e80010ebe0184578940b1a0a22d44dd83030aa61564586941716090c0e45a87770cb6195ca05886d161a0c0c03782408607058c112865d15f60c0c56c835b0d7a42cc4308813105a1ef491184092832359a436c77711a6196c32e875f27ca505c2768ad902c20d6c99f805d00de437c91083b3159e05644228a1d217221b299fcb05044a035459f8a1d027a060c3dc882708120f2c56748b5a58a26ec58a85f90cb61ddc32e865728161d7c11283752812503c99f8b0d00ba22d2a04c375044a1ddc56c8161281222a445088ab0f76202c4168d6722421024a0cc31d159d21b6058819703bd0c0e06a825306fa21b418154178abe22e200bc017048150262fc9408a81f094c99f816f0fb20d34065812ea7cb094c1be8eec919704ec1e588ca8a571af40b087590ebe1ed4405885b066614ac17f84d10d394cfe06a825322f60904086801303fe4894185834c99ab094c1be828691a30d5456548b989be20862a1853f02da10da3fbc423083e14fa250d33f19a90c0e8bd810c85f345ec08840cb88461a6c2ed4061a80609a432b865b0cba0004321875f254226ec57d8ad9281616e425f83f702c2018497092df1272086c0ff822b00ca0324a078a1d01962c342a988528197151c2a284df09d215245828b0f027a064445c406193762b640b084bf11a2100c15b92c5162a4f942fc8773115a02ac45488a10f762084420880b18ea448417c87f70fa62b3c50583030942117403080caa82b45ec0f45413861e1a72950c37925425046129886ca81f10dca06c0110481502e46985daa8130d740555407962a15445865405825e108c26f91988c4f17e43135403800208ea4c8ca17136626e40a18990a80343ac2a253ff8b5234b240dc81b16312b0e49e82df158521364268938917722ec9ef53fd8c764fd29fdc0e304314fe62d18586a72715149c9853ea7ef024414e53f5899a1a029f9d0b50882427a9f8c58927d3081c2a34a1182822842429c16510a54f9e3558b84a5f34f9c16892f8a7cf2ce41728a80a5f30b4c54d4853884e1af442946f18de2091497c5057a0ca110482b41f3875a2b92000d3e700021a040f984cd000125161d98827081107ce4a281f3000224e432993df92da4f76169894aa66b066c2d285868b4f169c902494583e60004329884d05d622ee16a8b38909b2bc416f8abe8e970e6414d41f383e625640f9890100024fa40f9884d0e9607cc99a89848e970fe432887510c860dbc45d90e322da08ac8a6837912ea25844b389870b72058435b874a91770dbc36987590ea222ec1bc855d003e15ac8f693dc91770dbc1fc875912ea244c4b0855d0b72033c10e813b02c2060c3da880b0f2e44840c5818f05fe) (q (ReplayFast.packedGroup 6 0x182c1d9875110e60d3c0c6865122da039c03080010eb21d7c894855d031629044668a55148a1adc18089df270a2044406885f102e05944578a5d14be13b427494128317157409d818b051604ec70582448317087432883f9171623845d8816113be16e4067855d03061ed44058797259a062c0c882b91772508c122c1570ad63c220c9c18d0ca21934055806101ce0b5407a89750b72033c4ac916d00c20b54489821d05a2248c1fc836f02760f540c983df0c16259c145818f048a0de44b08161060207ec40e8392848b000491f8f04832745b448983d502760fe43ac8751082e106c1bc81fd12c2064c305896705160c0478391931f5d064e4b0816106de08741d791a5053a026417f91410b124e144c08811032207ea0c6c0ab22da018407382d1066603d43a88c4310e645ac1a783b307be2aac5308b8317762864145818f173e0c049c292d70725061e35b83f9019e48b43fa8877057e1bdc37c82451d5102ae3f080f501ce1fc492e83b30ea221cc1a7865107f2018400087590c8644a405590e3030e2ddc5c388df16ce2d6c2dc876d13be0a2c37a86b710f2205c1cb86a503262de42d08b80830f19443ac86a717ce2e8c5df8301270a2044406885f102e4bf44578c03181639bc3548bf681570d3c328864d07f21d641f680ab14ca2e1c4778be71746157410e813b13be16e4067816103061ed4405885b0f2e4e1497e818b03220bfc6018c0b076213a493b858881570e341a786a714722d6c3528b7911be277c34481610ca22ddc06785b9043a157446e876d0c8606343da88a1030e02ac22c844b10a648745bf884f09be203c5598dd48fe3018416a89870d4e25623f0c33317060ccc3538c108f6f1674975432ba29a07fc1a440e784d645b419980f500c200045a688d7145a2c9432686510c9e176c1b783d502762d042dc80e7165a05843db894b22d60f7c9f59121065620323dbd16d145a2c9409d806107aa1d643a880a30fc22cd41ef841b03fa46941d7830d053a023400981531d2d039e07a8333169a19441358b2500c20004327864d0ea21d7c07394171295039e5a085b922da28b409d83d506de0b9c54083791b46453420b81ff07be0d2459a80cb01ce058c4dc8b468cdf0d8c58f426b81ea09aa2adc2a71d650cce03082ed05ae03d459c80f500c20b5c5a7855b01ea4ea4337855d22da018416b8a2d00c20b5c59287511432018416b916b07660f7c439834f165a4fac199466f81ea018417482d71501156e07a806105ae156c5a7460b8c320a6a2adc0f500c20b5c135cb510d4e2c9207ac65304d6280c13580f500c20bb44f5426b8cde182c13580f50ca601840008c0f179e0b94112877506ea2aac3db933f0ab625123dbc653181e2fcc3548b828cdf09ac07a865320920182305c26b01ea194c0308001181e30445e7876d07a20bac1728375044a260c5558409104e156e42e865311d6466432e8be3181e195c32d875f27424bf45ff940f173e22945c1426b8f6e09ac9ff806105da03d45e88bc30ab609ac000856b0fe217e4159917b1de909ae000860b00c20bb407a88e323322f443b9865d17820ba454d86570cb6190c3af86210aba17e425f866f111a217497e8bcb281e09aa3f8cbd10ad617e486047b780c20bb407a8bd317a21a9c5b746fb8d4a2db2305c06105de0bb44b680f5800203d43a886fb10e503d607a8653140603d403082ef120103d632980f50c16303a37dd17b229607a2305c0f500c2182c37d80d50ea2472c5c2822b229a0d3c871916d05d2190c55688ed18262ef4950876f0dea2e843f88c01050a220a37dc06105de2612305c7510c1608b420d83b310e60d3c07a8b8500c20ba432d865d00021d7c55688ed14c64a848cc8ba10df61edc1ef8bbd06020ccc2a488b9258d20268a7848903d11ede07a860b000223b432e8be500c20ba45568751045a106c329865b182650641f686290f6e30042b48433258e109c85347b7a5421d44439865b282a32e4561882c8df703d403082e9155a4a845d0860b170a298c3a8822d08360ecc439834f17ea1bec1ef8bbd0602156419946fb97ea2e143558c128c17018417780f513090cce09d8161043a060c3db832b90120caa07ac6fb01ea194c32e8be30b720ccc7c28b9e86671d445c1822b229a0d3c0b093e281eb1bec3298b830ca61bec530821d274219745f188eb000201843a8836f027603d4439897f0c162e7c1c386b702c2060c3da880b10b60ccc96692fd0602090c5ff8bbb1f02505414a882c8c171d44116841b0ca6196c32e8a191556182c0349405273925fe32986fb0d522fca07acdb91306019405180f48df71d4437d887312fe0e1c0008d7895870a547c0497f8ea22b0c37dc06105de25fc37d48c98a561a9c0dd46fb9f0a0184177865d000223244b0919906c61bea7c2c001254208ea544c13d151125fe9f089588df7018417787510c861d7c4ba896112b2244c2dc821d02763e142a4855b12fe25dc26f8543040e07fc20d86fb130216748a44f8582c21adc354818312ee1ed4353880b130e0ccc99f83df0602259a6bcc75110e60a14a0a4bd786c60dd45c84ab382c24d9a558c03b00f1284e50982b105463ee2509cfb1054e4152465cfc11d5521863ac87510e62122c39945a18b422182452c16117ad21d600b91988faf0004120452b8fae) (ReplayFast.packedGroup 6 0x214e5df8852a613301c608859114c14bf681684412019415e2299064933b415c4ce843d20b5356e0948d5aa43b186490e512983b244a24a7c773129d4be636293e4a2e70d8c9c244ed8d8e13b22d3c7030b4d3bb63678eeca25f17c48974f5987c245ca24dc5b9093517ae0278f58815f17ac05752d78a8e15a2969c6db1cf94b1e22790908fc7013c6d8427d8fc609f2850c43f08a6113485052bb887a113c83e5277a3be101a938c7590ebe151c1038584a4bb1654434c8691069494e0da814b001a029a754c5131d51492e2ee823c968b0b641798b44a45b0dcc502522781aa043233ac6751de548762f5931c9ee338cc7f982711ee129c6538899f06ea29e290bd0631cae1164836465f8bd212a432f50339baa40ca909c4850e65238e47588e2a3f319d48fa51e39fe6115c71951d18a1a10926f3cde7088237ba8dac5ff0bfa2fe233ad1e30ce946a6043931e94ff29fc54c82e1154d45be2808f309c971a2c3468e4a9c07144c2808e02a293144c78b5129807214648e851218d161ac2869d00b1c7e112c8144f7b9c7e40a41388f7aa18f04bc2b450c3a18238ee71d84572039430622784511c8542de427818b022a35ac2964e37a16e390c2208e36a16f115c9694e559caa115c83250a99352157455650a788a23822714d0a71c5a113c71450a788a24fba730d0a71cd2113c73050a788ae434a59ac69b1669427e26486f0a11318241568081249602a2819d033149941367f384431c653ebe7d78453087e403a7d6c4551c853e867d0844f087a403a7d0d007088240724dbcfa1055a40124ccc2a921863eb2416c9991059128625089b6a0672ea41e18af084e7128413989be933b113c82b4995932a26727e0c12b09e126561ba89949f6317e433b4f5d8a023d727d7d00b088240a27c2d253179d155e1c989f70aae2812779c77708193bae36c8ec28ceb1ddc33a4ea98a023c52740cb9f06b6280a73ecfef0db240a2705c4431dd537566ea8a45076e28726f5d1e323e937561e783b915c9372e05992269af34e845044999844a08844cc4bbf977e0eec1e98a44977f2efc1dc8a64948715ac2708568933b290c1ad899c99c34aec6074b958a922e52621c59f0e5d2ef62a6893a9773157463a4bb1934a04ba5d5c047049d2e962c991f895e700d4091815492e32bcc4b849c993d627244804b958fee4b225a9c2e316852d469978bc505be2d124a3c96b12f20b844a34afd96ea0d5c5ca4af395fa0bdc57949e393c6008a59cc12528352cd609884f495fb2bf45c84b2d80ca217a595c52d0a8d2c7e02390b6956700cc039497192be2acc4b1496592ca4c6c1ba836312bd25964b8890506b6259257ec2e3165525f635386a912f92bce16f8b2e95670b844a1494195662502561d30905ee0b8c5914ab392b60b844aa49c985be27224e5c9cb15662f5416f8b529567431c8d449cb95662622481c903268a23f417088f6920727b448182df13952ace8638970872715741c94a81824e147252ed14d03fe0d2a523c1e50a36077a516c7590ebe4fc24cbcf2f065241324cac99706ba2652513c34f10e6276a4f8c4bf13e5278e3b38765025246d24e8c5ab1b891bf60d086fc88131ddc20449b9850a0a041a542c7858e2f3a429ca4d17520f1c5e9433182c20cc23b6c2e116851be63b688530aaa1be24c2d0890cca421a37dc6fb16dd25fe4bf866d0cca3a024bfce7f0cd23a424b0c0d709691f863f08b7117560efc527494f8eea2f3a4a5c9e306ba27b24a2cba519c1248e270854291df3bcc3368669218123b65e783e3173d23ae22984551cd1238e84884571cc923862a2888291bf372c73e90b50896427a405c80b1499235e73e84572169233686592c89173007418a48af8bd210ca452c1ff15f920362e4880c91430064008825921d2016a441d2c9127521de79483212065217e4e8899707b227c2429ca0313d60b844e447f78fee5002427c1ff283920b64f5821d14991be637c8b468bb304942ec480b90162982406c5cb0cbd202e1708a2c8bb3202c97444e78eb21d7c2ec869d09ce008a405c5d906251fc61e583b5144d1f863f08a3b07722da23f0c3cb076a291a3cbc44321511db66078bd105c22d3a37dcb8305c22c9237ccbff05c22f2a37bc08b0112086237ac0110026038a296c053086d0cce35a842715e614b2168c619053903d604a8218819f503413340ab819e018405580f513920b5c50140cf819e500a135c9990286275a0c5c1fd24e102ae135806103160b4c1998bcf04d60ccc0558c0e84d709ac030818b05a2033c55645a18a3a049c0a943f98196147a010c0212426277a1c9c55917e909ae055806101ea4be4067c0cf099a09aa15fc4571bd509ae0678001048245ec0378110848b137c2b441938d4e1bea0c6c59d0b01062e19980f5169a062c31e93f5019d062e07a826b169d061e0ff9216819f061c067806105aa24020c3c0f51392033e07a8061019e061c17588ba830f018407a80cf27bd059600c843681cf039c4a782eb1679039e16a82d312e1033e07a80ab169e02ac03082d5130902ae03087510c86039c1fc82d101561c4c8b6818d0ca2064c439916b069e0ecc1ef816514722ddc46e8a8d16ce08742dc80cf14320a2c0c78b5b0aba05849168797103a1ed41cb81830e7604f40c3416581ea02ac0c9916b07be))) (q (ReplayFast.packedGroup 6 0x13a432a84b28e9316dc5bf47458d5616dc239871f0a5e2dfa38fc4b3096a1d6494844738b02160c3ac92a4851716e40c6828b08e5138e0d2921a8517063422785a309f231120c6c4210b7216dc271871f031a2f7c5ed8be709ba167c9bd418d8b6e0a2c38f84e30842215c3a2855f03191d1625e88e717ee4454381865509d2168c2c0418d897a215c210871f0e8a1c7c8ac856b08421d640c6471f8842152422785b90b6a16dc25e8bfd17c22fbc2af89ff18121d2487e80ab1a3d138e2da84e30e3e2fbc2af943318111d262da85b917c2080406b8981098a01946038749069e0dd49068bcc8e3f138c2dc871f17b6157c6bd8be48e3f12f442b842109c61c7c3a2c4b3083e445238fc42109c61d6438f84dd03191c7e32887590ebe12f442b842109c61d143a088e717e6195426284e912ee28b42c093750b121a7406b842f0b16295c0fe81a3034a0bfc4f18bb3240602e41e3881511661c7c310849091d313a432a44e38b6e0a2e5f685b7097a10842dc8bdf096e2d1c2da8bfd089e215c27190fd0966036c06f84390ba216748fd8bb7054233ec1458b0c89c716dc2dc8bdf0b6a2ff447487590caa138c0c6427985fe09e288ac4b321fa14bc21682090e0e16226d9ca2d09651c1e383870b0bb52bce32890fc884316e42db8af308da2f7c579846d0842113c6e78c45089e13e426e94371b6531162dc8c4517b535ee3538b7695e710842278dcf222a2bcc2b584f9286e35ec6d95437889e13f426b8dd710b2120c41b9183193d50ce3538b80a6b7035c25c511588422bcc22785b50abe2fbc622c50d1b9d2bce2da85b717f910862da85b708422ff42dc85b708da2f7a237c5130a0232ec5798c52884350dca19846f222a311404b84770412081c2108857097a50ec25c8535085a50f428d935aa87b16d410585b317de50f42898501038e32ea88ad4330842215c2dc85b50b6612f40ff820104062f84a1b943b097214d4216911517de144c2808cbb03a250f288ad4330b6a11442a4844f0abe27fc604874906de2e023a4c74903de07e43a09114a87b16c48b1856aa8771d7c2578546a86f113c6bdc52f087a35ea622d4330b7216d45f094370a5e12f462282150ece12e2622d433286e1454299852f084216d42d9821901262fbc28985b3087a11446578c45024e49d2a1bd35b2866113ca1b94398a0236caa1bc51b0b6a2fbaa1ac5b90b6a2f829adc44f1b66331428084d710b24d6aa19c5b90b4611b42ce8bdb08e72f9c3558b7688df11cc2dc85b508de2f82a18c03b017d50b62868dbca62300d491d4c8790d6165a631cc9318c6321c61085d3262111ae2dc85b5010e18342354075806e01d29a3c327268d4c469888c96a8571dfc36186e49673075c59c54218b7216d4a104c63992631bc6438805192d30762da942c89af16d42db868b09ad215e2e785c90b6a16cc2db8451089e113421e8c63183a370c6bd87d914f6013c987852f1b66140434584d710b220dc42b80d7084a447c012802f198a327ca17942a90af01cc012842489fb16d42db868b09fa50c442b84d6a86316d438c84fd0b2950be37b8105156550a62da85b70a021a2ca148424a85b1c642ca542b804604148825429a31e135aa13c089011e43f2a12c5b90b6a181c231542181061192182c691060950763be8416851f0abc1c782b9051d483e3038468a3df47bc2e4920ea8370ffc3628768a22715748894d4985d63522a0bc653028d503e02c940ea82b1b0c37350c9a192099a774cef908823ba2a09c91d00ca2682a07c5f1086d502e034806711f150163658544a7e3108c27091c0a54f0e8495353e78ca644349f882ca8d4b1a949f354018d2e1a4c3b453ff8d8e1da434b8546a7e3036414f53ef8e0a0ec26a4c22707a2102a6a3cd491a8e08629f5c6c10d7e176a9f2c40d03ee209c3dc91dea5cf089c97353e38d86157c37253e1a6f244649b852e7a5ce03ea9c9c2f71de54b960b1855525c94aae3c08872a3bf088c95551c9a3be3bca86dc7790e5d1d1e3a386769f6308a46be8fad8e5a07825a8c53d00ae10e254ec6c30a891666288911f10d21662541c82f0d1a4722422c367108924962e885d7124920862e485cd10424e4c492c4f5003610da2a8cac31c7e115c81442df8aa22a0c49282df1539251e5a889469587114c7d64a7d8c2611da4a0c433115e247e2f6876892372b0c4a045518aa20bdc170891a8aa329f4171891e866715441994f87a50a0b3c32e88ae980b008c8e0804d059d2fa62fc8a8e974f30142138be8911b0f041e68ba690bb1dcc7d843338c8e1dcc2fc8677111a224c42e8332977f423422b8e62953f2efc7ab48419f0e2b42199c841066524de49b8a9f05ee0bac5834937926e25aa4c4c98905d62c62571d0db27c22b341da8ae2a7c30f241db8b64a1b72bbc86d8b6c926f25e41768936953f2bbc54f8bc4a7bf2bd44538bd4a29314248a446238c462dc417789548c470bb4311539d8ba614b29c2c50d0a263c629b0c5c90ba21902564cfcb15924d84569536788ae3902554caa90bf22a9a9a2d0210a063c6299fc21f07b6028c0f5532f8c22190298fc7590e9a19fa98ec5a90e6d192e8668ffa85770aec32588410fe905366618044828f1dfc3424005829a00140a3531ba41a080488651eb836a06e47874f49a3d63b0a5dfc4411e91) (q (ReplayFast.packedGroup 6 0x21ca265c0d70996044a890c7790dcd43be2f686c3261d0a8630e83a10541431630786110ed13eb637b93fa9763194c5d8481b8b56123a0f9c1f31035245e1e7891692d70bcc4b54dc7a332176c30a82cc933729644cd814313b137063a6869c9b77495c1148219022602c48744da98ef21bb26c4c60f0c2a47c26b8d2a708221da2699c7ef0262446a553d35721de1ffa491c6c3124526263af87510dd9229e10082cc893f4f7c4c488a7093d25e64bc8d33154d355e28492729a670bc45e24a9985ea0bdc54c4985a19a2612424c77d109133de28985091ec933d614e8299197b18741d64c95a30600bc94148b39166240a638c2b12269315e2d48522968b2d1459b82dd178930663bf846e91230a944484b3b859e44344ccc001283122460178890929b18544cc489181de4ca216dc20f059d0b66448894d05b60b644b7494d929a0bc459d43078d1a0c1a5d8c77b0d09283e3a7875f0d090a4e1c7936505252666658829b01220b3a2aac55502c644dc972491981aa0b3a458c6151a6d222e31e882f8ef6473a338c88b0ce1200e1d98eab11622662400c0610cfd1fe63fc891900d223d23fcc06700ca267a3f7c6cf27d91f9e2be8b348e1b1c341d845e58946374217dc7e70ff20bea2e3c4a3281d093615c824c8aeb094c16744d1a3e603da234c161266e45ca1f8c7ef22e107ae2c881ea87232ec4421431d85720a42021c3f1197a0e4404e80431b8e080c10584291aae077c18e81b31a6645f428f8f5b065228da18ec0431b8e0e4404e83f10852355c6688cf5071e0c72214c3fd0406082c1fd83e51f5a0f9a18ec3f1197a0e4404e83fd0406082c6ab81df06390fc602193911b8d0e460218dc7260a3252123c50d2305010e02185011b52144c65e81270a1a36ec27c8247218a3252123c0430a2632f42868dbb0a0236a409384f922c2355c38d917d1a660ad41238d89264e33d49b190ef2451091e0218513197a14346dd85011b52049c27c91611aae0ad4310917d1a66091c346860726bd091e18f84d080870ff41ff8401008633d49928d890c0e2d5c64a802f2306020c418883b106e20f43d9888708d24dc41238cbd07220c841948d331aae0c442eb874a872321543038261046230641f882491a6645f46d4868b023a13648908575085221c435781490d6a4b9438b85e52645092608b82310d1a046c4388787049233da123c26104624d34699868d10e2178c6e040438086171c1238da88087182460c826107e232f41c89183008635c46994391997a182460c826107e2307c699911f00870c8408d868d006208c4418883b106e045c43887b30086221c67b83070bca20bc0a486af0d62063c1c8821d141d171e8be8d330d1a1824130823107fa0fec62b8c951b82178c3c885c710622004212880318e2355a62bc12722fa34cc2bd87e51b760e3c28c84d1a2c2355a123cd711a661a34268811f18ae091c8c1917b1929091e3048261046220c487c887122f632540408291048e00bc3c34d718c120984118934d22fa307c65e8da9005e02048c1811d0d1620c43c390f910e2091c1484c5784221d8c2a185c91b82115c62b8441261e35c28a9c5bd248d1ede26e87b6a22b13e40ab9384a22705bc3678843069a094c1c54ca78d1604746534eb9a20a05620f6cf9f1fa60e3c7f240fd928a282207bc0f703da03f2451c773104e20a4451888f0e8f1d1c36f46838c7a1a0a6e1c783082d36cea0790ca9af745fc0f44d1f8b9208ea07ac299012203d207dc0c70c920af48a980fa99f7144c8b74c5f966a04ba182c11f0609311636c8efa980f1d5c1a44ab7a4fa086253ed281014d12862478a7d092909ce13984a0956b432c8978eec93bf1b141a4478b93be19fa126c78b049928ce1ff8401156a0c0455b431d863a06cc5194bcd81d602a25dbc02d036602b25bfcadb06b626f25a3cabb15720ed455a4a2d803a004c0a949ff87fa080c10583fb27220f9c1f293051f5909ce201827292e344148ad4967844a089c4804961a3d63a4c0db8eb88de7011442b86f318bd23a611980810f0d239e290856291670d544b846f388821bca42bc45700891d162809183239a448226dc11d0a0a1a2c26d471f8f0619fa259c065030111ce0ff914c88df277c34244238b462f820d1c5a323c1067e0d1819e884308b420a41a5834a1c3c1d6441f9d022f3a145c659085a12e20cfc19f004509e623690fc831b0d8c889410f821e113c2268dc2821f16e42da85b7097a10840878bfd17c2063429784b312c219444c084c5180d06360c6844f2871043e145842110ae16dc13c810f0846107c23788e9180511be1458421097a11bc2d1871e88df043c0c684f92615107e2db84bd21fa12cc104852f235e300a087c2790516108442b84bd08de36cc20f911508421d642c49375097a0a2c13c846f1b6610bc239818d0e8a13142d1810f130d1d16210828b0ca209e425e84730b463042237c4bd08e616dc2d18c0284f306342db86ab16fe108445984bd10ae0a2c6d9841f222a215c0c6828b097a10843a2858b1166138c6d9841f0a6a1d649ba82790b1210bc26288e7021f067c0d181fd083e13e401180b9021e017423742798ca21d640f78bbb14c2195413c8a0291cf1d640f7891312ce195448082798d3a04f413c48b3897a215c210818d05161aac21187490a5e) (ReplayFast.packedGroup 6 0x466a131c01104c50fd60228cc30ec20d3c3a986e70426090c1a583f4994f0c4c00a82409923146c8ad478f88a601121fac2052769053623083f50b16148c3b0814d0ea61b9c3c7431982360c640a44c8d907a21546634c3b80c6000a613d11f1062045c08d868d267a447c294883706c64cb25fdc0310056309a5d9d2c91a8d2e3e05d88d48d7b0d545c7414d8d7a090c0a64b4b90721d6a444c6b10b8a43da35ec6bd050a338c118885711112a0e1908a82911311841fa858b0a424f2c02285e109aa13e43b28753187600c43ad886f06421a34418883718461504438888718d6180c35885dd19551efe2298c588eb700c42124529a23e00c429446bd8b1616ec2df823b047245fc3df46b996f216ce09d8a5687eb143435c87530eb6162c2d9872f0c7a0fd42df848308f6295c10b820517b62c144448ca70d79222610b82051922028c35ec11312ed16ce35c85b317f62fda2d9c5bb12f216cc2c68a648b6716ec2c7c97914bd15ce2c6858f14ca18f453043f58a1a1ae45a58a570b7a16fc5ed8bed084e01145fd8bf70c7a2fcc58285bb17de15cc36e82430d7a32342df8bdb17f62fdc31e8bf30c8e1d6c3a9858b0e660ecc31091f717860f7c2d983f517651af63b2821705ae0b3c5a145b38d7a16fc5ed86470c421d4c2d9876111121dcc5fa86e7196b0dfc90346bd8b7a2fb43a987610d6a1af45fa93cf173132362df84bf17b52fee35c8a570b7616445f74b4b8d724c146468a57036a055c65a46b996961ae4286858b0eca1d6c3a993d50e5e365c0228d0b0cfe1c643328bfa8d73162c106820508c2078405e86b92553172c1204b4b8a1a117c2c5820d040a11840f0875b0ea616ec5f792a927aa513c5a552a98b7a16ec95484eea89f1cbca26c71917ed512e2e68240a8930d9c4dd544785c247e23f8c2e10fe11bfe27a86ff0e65511631a863b0bb5463631b863f2759329e2618bf28eeb08943ba9184912f0fec3c194008f631a3438d86090d62225c87c811705251e4e1938177194d140e18d918d0f61136608e850309b1150628687190f26109217dc2fb02d21502a21ca390b222e028a2c703228951063f78384a22f16940cd91169b4f015c6d3533f8b224cfaa1fd27503c14fae11480bb0b564d6692b81e0a2f3026430f829ca22f08a48bc46c781be008a29fd12f096e503a17dc53f21961b1c1894291854a0bec1484c19a5d6120427143918722503c776491f8ebe1d44373454f82820d9c2a7816326b2101a42ec22300ca445c42e45e98bd2247a00bc0171831371e00b8dc69b77005c6dd478b802e1e2a33cc0170cf11c1e00b8706833f005c0cf446f802e11ba602c0171809496600b9258a4af005c92b53ad802e4faa90fc017243d278e00b89e29b97005c6e546fd802e1bf292dc01724b5228600b88a08cab005c32a4195802e0652974c01725d14af600b92bca28f005c8a3525f802e497a93ac01724e9471600b91c4916f005c45b5163802e458a8aac01722a9454600b9150a1d3005c87450eb802e43aa86fc01721bd008e00b80228bb7005c2ed5279a75a49e2666c7190c611ebe19388870f5e3332a1ec5c50f194fe63ac868487f317341fc4429a60a10a2621c703188546fe0ce91be9247157c49153938e064fe28f7c2272725470614091ee996f1afc690410f821e32da686c10f1a19313e0878c4e9b43043c6d04d9f821e367a698c10f1a6133c60878cf0991f043c6474da5821e36926c1c10f1b0536660878d989ad3043c6b44d9b821e366a5ebc017238123b65eb88eca4a700b492943f98ba60fe29cdc55327354b4e1a792d2932b100c4ca4ba5843a2e923f6c2330fd92ee61b18bb887c70d6c1f14175a37a05d2a1dc0d721f935560878d54a53b00bc98046718ce24a72930c75124c150e6100914c9a934fbc1f246758ee23522064c0c925cd0d1e3238674868b0d1c1a2874f08e5488e1d481fd24460eaa998c37f00ed46fe18483b0a24714bc94249d993b218a44ee4f19a662041c891804b00922302283cf170a0e3c6276fc75f0ea21b92736c6c10be52a6646f8455089a10fc73649798b1e164c605496192c246fa16fcedf210a06d479f42d985b20b7a367c16f0d9e24bc865496b92f22a644b58920a86f05dc0bd8e3ea867110c2208e68a39308948e48d66948f08a452353fb8efe473a729ce530882396282dc44308ae416a9f9c4bb099d4fb63bf86e6a7bf1b144dc430586360c129bdc7590e653f1622b8fc4a3ab08a48ea53758d8a0d2a9b2c7570e6506363b985f903194d7e3af85469ce339c42208e8c8b5b16b429053498efa21ca44ec5a90919201e1b58377170915d606a8574860b1a341828807113a4d2299bc19907512a9e3328aa6a0f341e42209090a14b4fcc21e844f21494c9e2d5851ca6471e0420b4bab8bce2eaa972c6e725a31d5c39852a5891204528e5c3dd23954a4619f8264a50308ac96f527d84564b42911c74d0835173e3be83df2446469200bc5cf002d49ce84684fb2129491e10381ff03c542ee28090baa453038439c51cba1a2472a3c5c5c90ba61e2a90dc783248235c48a65203898e503a6dacdb503c147ce2d48520a3d74a3c6d882cea35f1c9c3908768a33315744eb517d8992503a74fd40109e90e8e74f83a322e945c62978520a2df17b4367930ea26f133491851358e9e)))) (q (q (ReplayFast.packedGroup 6 0x3f472d51ab880a27a28cdc01b180946662af928483c7082410081e2a2ef1d5c3a686e694b7503c6bb4a4b94960f441e78a5a922f0f4448b494581aa100405b81991eb216fc92f805121d62512525cbc907b6292a02ac08d00aa4a4a8b1c90f07b625ca8a3c75f0ea21b9c0554c19811a187c8ce8c1908ed16f659d82cf0ea21d6490944d3809e503c8f54055811a134c0e680550b79450e0b8820c87c70f8c4b1513fa0fa115c72e5127a75a118288ec12503c5441619d8d72a20314dc21a50c9888241fa862c22d02253abe6f28bd588ae3b8a59ec04f156524462649130921b2cf416b8bd491f304940114017899a18ec00b48f19222243447c814311e1243609e81411219244647f89570276244274fceaf26513416114819903c12d866828ad09387449405f466f970a19bc4e149dd9d3e24e2338c6712772510c1b18b608ce319c44eac36316b519c64e189d913ba275416b86490ce13f068cc8b849f5b43ac2a34f8d812e08327aec19f0b092dc617582ef16e13c66101821502253ae616780491565252e92789da928b04a40b840fd928a252c07e4d418462350274fc4c115f53a1e05990de8cd319a46664dbb8166008a6d3c01d0cf1365e039801b0cf1363638c9026884f109c8054d719ae22f9a6b9c687062535c625f8c109adf12fc52a4d5396ee12fc5c14d478aa6300a6a2c61b08ed1c1e38385869a83181c34591271f0534ee4d291fb27290fa6109872f07fa0fa25e6c02717991f8e7d087e3218534a68bb83aa9a1f0de41434d0ba71a2cd2671c2290b7d332e1bf93ed27661b0435f944525e1331e8db86150921068614a81a124720b32644c3991349320633e818680a30154028820c89b31a2c26c4c6b9dda13ca62cc321267931560e1820c98a300d410c4c4d8a1a3d72623c70507be1cca620c651098e43f425b93f6867b0fec19f833d128230de04a820c84431b149e7418984420d9c0c44c2f821216f244bc20d24ae0862022c045112d308e0228da68bd301142f44c17808a50fa606c0451e312fc60228fac976701148624ab7808a3a7a4b8c045235d25060228d7091b7011490d48d9808a36ea460c045156d215e0228eb881eb011407a47cd808a50ba3dfc04512e11e3e0228fc08f1301149ff46f7808a1bda3b4c04528011d9602289408ec301148644753808a506a0adc04502b51bce0228d8c8ddf011437746dd808a4dda343c0452489178602292b28b7f011495f45bd808a451a095c045025516ee022927489ab011489f44d3808a230224dc04523551186022916287eb01148a14219808a1a1a10bc0452209084e0228768841b011410c419584520652102c04528023a1a0a6c04503861a1a0a4c0451b4e10da043c615053645e48fd4045829216f42b180450b7e16f4043938f08821354018814900ba0fd40a686f309f214543ad8d6f106220ec41b868b023a21543d98887268e14a426c911d08c21aba0a4c5bf0b7a021c9c7878f17e235ca043c08702921d4c2de87612762085c10987530b7a081410687610dd22eca126c68d065e4cf488093468293021c3a987610dce0fd45c286d90089021e022808708ae16f4229856318b1021e02284570f7e0524022827f19c609a426a824d0062178422b82170eca0b3c0a686f30ea616f42df851518aa04742208c51188e332c21a93c90cfe00fc00c8c4d255e021c6174461843a1552126cc0d0089021e11880870499052e9318ca48293320466393d7008a310427c918310761ecc0a484d3008a481c663814d0de6145427c91831062115c2f08c5518d630bc345879082931354022920709f2126c08e80310bc20fd42de85bf0296052410e81ab08ae305c6358c4d0d16460c3038745106221c438b87150462236c23088d8893705343798cc70a2a011422b8c5488c3126c36e43f590ae11841fa914b0f1e3162230c5bb07ea05343798765042e0814106878903ba1f3423085dd19fa452c12082cf19c6322400992af10ae30dc61782a50572485455e4bfba78609023c4c78908c311843e6c51309a91e262dd814d0de616f410287cc88c30fd48a58045181a1d941fa804508c2452c5fd87530cfe0534379845718d619946118789090230bc62682a72715308e1fa80450cca452c61182b316251f3639687cd240d33ae8a58d76999705343798217040a16fc7c684ce990301140a686f3090e3142620c45718451e2601d83f50eca085c120917f0b9609fc1678ca48b770fd426a832910ae452c62043f587ea16ec69d832909a916ee1fa85bb0b7a342c69493951a8a1a2c0a686f3008a17843c48ccb09aa45ec2828c811a8e33ac1198d971aa611fc6a0860d1a1d365e1fa85e10b7616f46858d29272a351434587911062460a6a3c753040a0e648a683e699970fd42dd85bd1a1634a49ca8d450a020534379872d1aa61e2402285e10d1645ec640918310621e4467583990482004c00a829f0bae0c523c4c3f51a1634a4665814d0de61cb46a985cb008a17842dd85bd272a351434584d5223e20c43c88ceb07321e2400e829e99971d843a986e7008a0fd42de814d0de6085c1098205041a13542ee8d53199616ac2a685651a8d332e2f083f50b7616f46858d29272a3514345911f10621e446658cea9a170c8426a4cc7808a115c3df4947920605044a34cc3857219941484cab8022) (q (ReplayFast.packedGroup 6 0xac41578b5c8547108489241eb819a17741208013255e00dc07381eb265a115c8b841eb819a17741208013255e00dc07382a3055e377a066c1eb01ce03342de80370502090494785c90fb23b6c2208a6f056642622dec0cd01ce07ac10dcbd5268d033606685dd048200dc00881eb050e095c10d8e5b1cc2092e2638436843703342ee8241006e0a1c12b8011272207ac20091470436238c72d8e61224610dc9428bbf237a14d4931897109922d32066c5dd048200dc0128011272207ac20080e704fe4a3c125865313de44344a6927511c6396c7308437086a11ec2f6867d090a14bc8fd8213177e0e9475780cd1cce2eb472f856f14bd033622b8f8b212a420c820927300820332125c27f251e1774120803703d6039c2de84cf1cc107ae15782b101ce092c77d81eb0d420a1c9478037048217243ec88fa8d43039c12582b1055e0a0453345bd81aa16f4088424b8bba090401b81eb055e0a8c073828704961a848de940f1d611a862ee8241006e3ab43298dc3050e094c12b80130802185465885db0e121a8433e8213275a276a350c5dd048200dc1438ead1b86094ca0b89da849707ac2ee8241006e0a1c15780e7228e086c12592b316e23ab4202890f07aa2552125c25304ae17741208037080204446c484c913da503c4ed92ba8437507445341eb855e0ac4073828516ba039c15882af04fe0a140f584010bba4e441208011002a086c32989ef221a2534104820124ea4904350891705d6092c2428b2d1bda2932125c4010ca6443410486a10402490494782b704d235dc7528685086e1d342e985df075a0c4c196824b10be1f6c0328839223e376a350c77b220a1bba10dc0e705620abc13f828503d64a3c2678db91bd107ae06a81110b7a2d72073d17b260a172c00086a1194a28545098eb91f7a31845a481eb0db2039a0f5d30522f6172c3508ca5142a284c0008eb91f7a31842e6803b1d8a507420a84171b8602fc045821b0ed61d3493c801d075e1b6c0f58315108615a2630c2a3056231847e84fbda5e24c8c46a4eb9a2f6172c3508ca5260a3ae45a48951089e041c7de4eb985460ac47e8844f08ae3ef40838e2e942b45ec2e586a1194a4c14142895105460ac450a46a1a2f600042e59305007641a483f80bf0d423ae4340867f098e121c88e8281235f503c72d511d859e19e49f38209040244748684eb9a2f6000483f8eb920fe45ec0009069007602fc98285c90d4246bc7628401050e25447308e5b11c6094c1608055090e448c290894919f624da8d7c27f050a4a3c167852d1cb51a868bd800120fe172498282b10d421a0426391af1d720a1c9bbd40f14ed46be13f8285235d1a86158917b000241fc3508eb985023ae2350d07f22f60004834803b017e4ddc7629305050e094c4a486a0a6ef45ec00085c9260a09fc142928f235f0b3c2968a76a0ff45ec00090690802172c2e4803b123247c406a828104aa34dc011819d20fe398472d88e3021229ec10651ab82c20c0a83fc03b22f60004834891904aa008c13f825305020ac48bd85cb000247c469b819d084203548348401260a00ec53b8f8721d6083408482291316120439b907f0dd6248c8918157149646dc8d58c4ca0ff276c83f91aea69714d4368507f88a2419a76dd07f05663b6a95dcde308863b3a864c203042a0452770c115042a42da768cd630c5e232c8bc849322660064025804f05a24bc433f874f125d358e6b182b32132114c8494d639dc6114c7704c839196320c1598d63213217548644c83990617545374b31919645e424849cd840e1bf407a45d5886a1f6429b85d50419245686f92e901351b6e48a86d90db64242169c2d326962cc41ad89cc945f0b4c5174eb3889e3b426efcddf08ae3aca8b8cee3054a3efa4a8d37724be115c4a84fc9890e3f2283bc43f08a641f27e4c56922e215aa7e2d2bb210e110483b4e2b88ae38aa7e1c6fd075d39d67e18fc894ef29dc22b84411ce9389e9d18fc51c4d4e8e22084431c5929be5378ee2a5af14bc21a4bd5a4be0acc5ea525f88ae42628f0ca4325ad44fe9d686e6914f105493188a69cb750cc89f4b4d8a4224dc2828c4c857f0afc77a498ba1fa296a4a8c2a71f7d250e79c8e5b02f241ba48ad0530dae413a0f5c0bf00f207ac509894305aa0bbc5a641eb813a2454310848b23c225440f5898a9287260c16b88f706c6250a5aac5cb0bae329a5a4cfbf054e42624a8c91513060b5c0f5862912a1262e16a8b55145e4cfc5a44915a4be245416a8b5507b628ba48ac91507b6262a9bbce6b054e38929a3ce6b05663792882d10523493a9675280f31bb92dc61758b708117022c05f533d817e007437b853702e14cb671282a51bc94afe48f92f0a56f252497889daa56749d48a382cd24c616bc948d39103cd49d610482012722077a931c5dd0d1d49162e482648bdf17bc94851638ef6451c33f4c45988a0c945c24b7185de4adc5b84917922e458a622c2b1055e311276cd24505620abc76c49eda24e19024a4c41f11fa0bb4177895f06aa255247ec8fd05da4e8a47ec8fd05de27b2485c24304c21a1c1a18bb30bb507ae17782d7121625440f58948a4bf0bbc16b890b07b62542922cecd0566415291cc36f06ce243290dc24304c208348748760a4271de439851f7800245ea8dbd0730a223ce28d7c68112fe) (ReplayFast.packedGroup 6 0x824038803b22f6075c5eb85cd062204cc3ed93f102ea299a1f1c5bd0fae229c65b880919064a2c143824304ae0f8c5a488ed041e0f8c31191bd00e200ec0ee81d717ae23f44a48cd5126e248c26781751aed33560a091b7054e3c1265bc7d701aa47c48fb936a990716f43eb91bd101209fc16582c901ba36c4533ce27054e29da3ebc03705021f5c16548a78b7a202445392a1175a299c96f82011693247c1664a6792a202ac16680d9286223024a8d1f10ea221ca453c5bd1012229c945914723e20b3406c943111db25247ca48a78b7a09fc7c089508b7b01c447685bd07ba229c01b828114cd229e47685bd250201c41ee8943254220240f488c111da01c42de83dd128607a4940916d045609fc0b98a67007a078439cc5ab0fb516f65a48739050e16f406a80dd22651ce647692a116920a0412a88a715620b044048f950cd61e04a0a86e7250a1d5c39c872f12f62ba4774871918220bbc4c348c18cd63e52453c2c30582100403892ab229e07a4116803b22f641a44a185cb090e13241cf88a71182503c4414c61807a462410c801d08264a9c1094b4991da01c4200837f015609fc16780d9254e24643ee928f0822452c5a44bbf9d3a115c6ed4a6f9d3a0acc7b54a678482172c0008da7053d23b6476895092fb15f424e497b856629da16dccd50d9a02ac16d834c92df2f54190903905663b1a476c07101aa16f463088ed07c24dac4a1c96f22f523b663080d50b7a2024200807107ca0e6414b83a111da004401e803b046e04444a182870486095c12982c30bb6449c4ed8bd500e20f941cf897d13d2508c4bd494381aa202413f82cf0ebe02ac43a8cb70d3a34b428a80d50b7a47ac5378a67164523b603883e5052a318406a85bd101209040008919048609fc1298255004623b40888bbf19061bac4ed8942990701c41f2839f114a0e640888bbf0266320c272897a990701c41f2839f114a0e640888bbf0266290c617c5630ef250525dfc157024e2efc2d4851c977f055c03883e5073e459c0ae897b899212745fc48ed80e20f9414a802307420e7c1cc80d508020ecc61788ed0dd6276c00f897b0266147c875854c91db00042e6807107ca0e841cf82950732035420083b3190604ac08488ed07420e7c14a839908022efc39585a3042614c42774bbf81aa1cbc5df87790ac9320e099884f21d6121c4734c2f985e055c476d1ed0ef2276c86c88ec98c3035463085bd806e0a042de824098c303540388c45967e0fba60ac12b21f5303e395821297f316a42494943942a28145fc82b312852fe68c88de2942b2fe41598a1497f33b4c36b8ed697ab3a541598f388e7335dc26784790e712efe20090eb041a04cc084852f09d612345c8d2b509390fae1cf81c907d52856965906e901301c42ee9267142a2efc5d6914710120b34100914d0e5245ec5c84bbf8bba4efc5bd4bad84fe0dfc05582ca972301c42ee824100262dec00a801125425064320932f059a175c104820106264b7c1d883ed257a1f6a5bdd26307be32c25afc6d916e105e65358b2d16be05e41528de296e33c2c1528e9c96bb3edc1528ed6969b3c241528e9a965b3ed41528ed294d73a541528f04942b499c03893910bba10048bd8241002a28548de8a6b228e0a1c94582cd281e08241008d77142612140f04a6b942a46f42ee82410022499c13f8f81059636c45354a158bba0904009807124ce4e44200861524c632c495387290e5a0f845969147050e095c2ed82a322a614849428a14965b01c493187290bba090400992a70022499c200827f251e2cb45a4ca6b166317a421b4b2d84fe498c03885dd0482004c65883e10e5a1c4c00892672722035448c91eb015621d43698689142a13e459186ad269e226a591cb231c12110c7a64b2388ae11046ff4a15942a29be11e8bc2942b2854533c9e905da266a50ac50d1e96110c7034a1387ca0fbc3948d7327dd1b3636686c90bb527b60cf8586931b186c1094951a0920bb44a8497d80e20ecc17688ec92f7155c27092c892df172c69b48ed940623b460745038d1a140a1f1c49f11fa388c1f149579dce110477848119232365a1f1c55d07c6255c45692cd02c225bc40887bb23bd25b64a682ca92bf00740b8495792be0bbc5c849558e5a0fba4a8c2ef12d9245e2008615058627b21f1c07107660bac17683e2918308342b388c102e204ac290490f84260ec434386d08fb71f6c465897b05de2fe2465c8cb05de34245bd48cb92fa255a3edc6a50fb626341778c14914f100414f90eb055d217e2079165052a07841f647db8d521a945c482ef12b91bbe2f081cf038a450a158c39f012a32c2157c39f04190a8e20087290c6e18fc3b485da847b0bb45f9421b91e20bbc0f5ca59133627da073c7230e52084a066c6e10dc6084a038c0cd221601c407380cd03d6254410d8ca50b96455a038c0cd055e01c411e80e705450abe0668cd3047a039c06682a3a2fe086a11ec0cd05460abc038c037047a000433c82cf003601c2157c2a3251e0ac407380cd055e29dc8ab85c9000214b416745bd80020b3a151c0cd19a607ae07380cd22fe0aba073d207019b16f401b80cd01ce0a140f588cb0482172c14e82a31db200043778ed11ac600649fb8b310216132464146ef880a31149788325215e1a8616b8b228b7b07ac073821b055f))) (q (ReplayFast.packedGroup 6 0x2336038866b015e18bc01d930511e609042e58ca514ce172447688cc91e71d541fe875d185123b608484c90291233603880af208e18bc335803b11920a1c98282410b96329453385c9219238a485b82a704520f941c2870527de1de49cc91ed0d42233a464c0af00e2090c98b82611aee04242448a67011a329414c85d1073e1d82335c0af0cd601c2460c34306760a1a11ec757073a0d320b9c1730479176601e85d8913f46fc01146bd82761af45178a4e8d7b0bb416b8a28847b08f45e246a1938e27a41768a588cd72e3c1f7465b914a4dac11483e1042a03d22f7c725181d05d699c820102e914ae76982b320dd08860848101041907ce85782ed0d4105d69fb85d10ec105ce17682d7166d02be0ba8173015e07cc8f4807683e705d40578173044207cc03b422182ea02bc0b981c119a63e020f9d1f11f0208b44a880ab0cb6107465c40af82e605d4057852b28060b2a057c17502e602bc2f7822103e517be2f7817302ea07048f88f81228e33f429540af815e17be0b991bd13de503c0ba852b23ae149e71382a505f502be0b98175015e149c29582cb059202ac100841d03e514ae0b991bd281e299a293c175240d02be0b98175038247c47c08999015e299a110c77d02e610040388723044202ac16582cd0426080419f914c867b18cc3bd86390e460ac6366821284cb1d5c1ce8348848b0f9c1858d2883e708ec11c85c90002004413282ca83770064460417382ea442c12282b102e60ba4055871f00e209140b982e90bde07a40ba81bb03e50ba63c0822083770cf44644173848a17bc0f482b102ea100403881bb070e4394174928f02e608ac11d83898b9205221c3c97b05f7379c22b8e0a85d30cf43c0840121ca4a3c1f683a10472004459842e7984610d20ddc0ab0e3e07cc1c38f9505ce06ec17d42e785ce0ba457f433d87be08e411d8013277506ee8b681ba85f723341c385270a5619ac11c813b007a2f520ddc1bb03e61a9c29542e5881e0cf2122c175048a1af403b424585f6194c1c4825d02ea0ac48e7877b0d7a09142f7868100e2131c172940f086e10d416785d10fde03649be42e5a39e1dfc4bd868715d224ec2b486cf0e323ba2122c24505ca0b9c4b9438982ea0ac417d91cf0efe17bc1c4889f1f291af617d82b127e90bee17d817503820ac403886bd07c202ec2d7919d09251af603883e502ea070417d80d500e20e641d086bd0bde23b42649403059e1bbca0791130d0e15a4885893a91db05d40e08809a2160442377c7790ea51af60ba81c101aa0e048a382cf0d2b08e411d8011248917be0ba917e85f705d40e080d505f602ec885936a85f70fbc03842db8a5e22ba158c2b102ea479a158d2630d2a194c91884c7091212140388783056205d420082db04560f740f0920d196225340098019003a0364a078159112e17bc19e86ef2212084c1c3855f258645d216dc07124c618ec34a878302ea202403b86532462131c242861508020fb41d086bd04261b341c3920d04022cec17d940f19560b6a466c8f305de26aa404c69501aa2cec161913724c51a5603883e7052a0fbc15881750d2a1f5e31d823a8d7b194c200877f275a084a34ac40126c2070406a822901762cec089810d00a20834132848502ce305a343c54911990bee24d8264848b2a84175892882eb05d417d824513de474c100827f24190bee0ba807105f61a1c8e7877b07cd1a1e17d817500e218f41f346238a263132308c20104124f4a17dc175048a27bc12b91d30412194c20082fb0ef64fbc8e7868723890bee12287d705f605d412289ef04a6474c10491cf0e9a0ec48a0874f0ca64bc406c820f23d246f495b8385281e20242a3862285f709143eb82fa87f32dbc35e89ea85f705d412289ef04a6095c8e98209237a503c34a85dd272209fc1208611002a0ec4189914105f6175c1fc86eb17791a5612291bd02ea27bca07825304ae474c10782010412194c200807107de17749c89305048218440f0801507620c4c6b986950efe24ba308c61111b71c242ed48c18022466a453d1530d96176a445c9d513ad091612281750ca600dc14086792376217e00d91328fbb175c14f45318a6214822dec56b282a158a2b0cafd17b109160ba865300e2091438f85dd0ac20f7c9e845618ca648c438f93910bba1e0c2008485098e16f4906931b03fe080412b940f1b8e01143c48521199615845de45bd8ca648c438f84c7090a12243c1939108020dfc207885f0fba236c95383eb96620b6e16d85230a4214c42b442dba6e616f2122c175111605d403882450ca61004978877f0bba18549d6821307420f9a122c17500e209148e783e707320a5c16d8287253e0faa311c5690c450fae4ed82c100e20f9c14a83ef239e1d343a786810ca61004263940f10120fac311480993b63e52311c03b22f62e5400f43eb8dba15a42d58e6f093a124c0eb83ea848b05d4329840100e217749c8861507de0f9c1cc83a105b60a1c12b82530582371c122867d090a131c3b4821322a6503c2909373177909164ed865308021a143a7869d048a4f042ab9216848b091436e42db84fe0e1488682db041e17741a6874f239d16f62ab893a87d707741f581d30a4214cc10643e38ed214820bac071101216f43eb88a7196e0f8c9508bad25020f748b6828704ae230405582cd041e) (q (ReplayFast.packedGroup 6 0xbbe59382ef05ae23da2add3db15bd14e691f939902ae301c8f643e380e218fc31b8723228e0ac210dc0af02ea0574038842918360f7c10d83e3050e12c698b931514cd0f8e0b980af02ea306c0ae842904360f8c1bf8343099e0e1c2518bf902ae15ac2ab8a6f08ae38121f1c42902e602bc0ba821b0686124424a91790b52055c2394343868614e210dc07102ba05d40578c1b08521df431f8637096202ac1ef829b0e461cb40b983fb2722149c23985e904360f8c2ed44b186fe44fa214c15d09620ba40ba80af24f2057460d84b106f210a40b98f9526422b7c1b78b26824700f491f939902a6172c00e812102460a7413283b08a732b7c593813b278d12c60578175183605cc0ae84b106fe0a1c98b8387019f4d8406744b182ea02bc93c9321096110a60ae80af18360de40b989990bba4e44931932f08521e043a94429815e49e42148343096348443538ade88532d7c53543e992c60b54597434385de0b5c82140cf850e177406741a78bba4d8432085d726962eca0bac17302ba08b40888ee50992069c0ae83fb045a02bc0b988a500e205d41ee80f5022213241a18d0f281e149a1a1c15d25c202ac1fd822d015e05cc452807102ea0f7407a916d022213240868527262e14b414385c90ba2174c2f68411247e084c88b871082eb05cc0ae822d0222132477281750686069e0b9815d07f6069a1a1c15d02e6229403883791432343c3a7877d281e0d241f683990a4d05d60b98111099205741168ee507f605d40d3c1a7047505d60b9811109920574116810d01a2034c45283fb015e01c40ba877d07be03d4293852d1662174439287030e4648f20bac17302ba08b408680d31dca02bc03883ed068621cc143874d04ce05d42e485d3194e0ec21a1c07107da05cc08884c902ba4b84055822d021a03440698ee507f602bc2088343048248fc00a8d7307d20e1c59883a1082610a45c18473140604ec53044738cd62efc1528df488530b5c2fc8b4e8827104c2ad8efa88270a941598fd087d32dec99783b0868705cc0ae83fb034f17242ee8149070d05ce0b980af02ba0fa40388c1b0076230c1bc828704b2096c1fd834304560f7405a9305128643a490d8bf1034e12ac53341a782ba0fa4057817318360de4038834307ba4c1417481dd03ae08ac8a6874f050e096412d83fb007602d487488bd134a1484461848d0ad6069c54c434382ba0fa403880af02e6306c17480ab0076230c1bc828704b2096c1fd8079286212c400e8489090e45ec2e6834307da0c543be8b9308e622f21a1c3fb06861d34209842886870fec8a681ff04ca084c1a183b0896305cc057815d07d2306ca188089011e45ec000837913160a1a214c6f71ab60ec21f4c15d07f602bc038803b02e6306c1f483df22da45ec9828943286217240008019003a099c143837f081e1bdc0b88429090e299c038882307f64cf45a885231eb6086c2ab886d17e510a61fd86f7011e01c4411916d091a509c2f785a91b7214e410d85571ea50fa60578173183605748bd85c908520dfc94083e9050d10a6057807122f6172c65285c9260a00ec0b988c302ba0fec258822b016a07745338429184605248759155034e12ac24644b1815e01c48bd85cb194a17240b98823260a306c01d815d07f650c400c8267050e103c37b8a6716a24cf428f87da87d34c4ca1841a7984608342588bf082e701c40ae817322f617248bf92e107be250c3be930522da08b401d83fb228a0fa408084c9090e08645c981a70a4620842198a668853308c21c417388520404057807122f6172c65285cd0b9205748bf92e101760fb4982822d00760fec10c8a67090e13247e481490a4642ac7ad8172885345ec2e483e982ba08b41fd90b71aed069e24380bb016615ac2b4852121d613848ac816a82e72fcc16b8b4282d7088437b81a682bb10a4057862f02d6044482383e9070e05cc0ae917d050d05763178ee5022201c426488c90c5e1324823837d01560ffc038870507c2196c9f79399067617bc24986a10022006412085c90b96057421946a180e20f849f79399086e10d42e485d10482004c0aec47702ba1edc8ac86a10aae2d3232dd1790e550fa6057816b0c5e10a41ff811100e217741f482410e461ca40088013255e13245988526885302bc317816b1dca0444038817308520e1c32d8ee50222132443293ef11930f949b585af0a5a326c153486590ca09040088015140210da432c5c90b9a219421b465b80e218bc0888ee5085245e432d83e507fa1c14395c6bd092613243958b308d7b004400c9269048110a62ee9391085209047d88013002a0f9495793ef1426427c189417382d602bc317807107de0f9c1fe83e9070e3b94088936b095608a40a485c9247e090400a80d10ba20a742e988a50de607cc95e8db502e6380c3358141138d19ae22b8b7087d33b94088848527220fbc153c22903c105ae1f480710cd602bc317816b040e062c0e484890992121c5c983e5073e0e6c533940f069905ae1f483ff007602bc31782a7044205ac0b790e9011a122453384390b920902153c3e907fe00ec33580af0c5e01c46bb81f304824c142e485cb216e32941148e2907ca271c15393ef27321af446743e980e200ec33580af0c5e411c464828704824c1400088cd031607241f284870e0a2e4c1f487790709) (ReplayFast.packedGroup 6 0x4fd22adc19507dd14e6000905c8a634ba49b5452b800214a67cf8ff5055a3ada175c10505d5133611189128997184c87e44738d9a0d22022c0450a4103e604a80f8885301944934413a55a443214bc29707321b341a643f58a2614a21f4c35517410f8e1b1836f16b50d16115920c85df025414f42ed8ee61b7a175c0ff042e437a16bd34907d90b4e5288a3506ae28fa157c6150d1e4eb439486e8854b034495e41f3931224620c9c3fd04260fd446d41238e120ec2057ca430265005e15780f48003000400b910a80e34eb4372401787c6000400b8123050a4afc055871f015e0baa00bc0710002048c0c9801701560bb20c9c123002e02ac0c9877b274d064e09193f5024601c40c982d703e5064e09182a5002e000403780af0452132c0f9874f0f0619f4640811301a24abc17785450a86503c9748d3309c2155c1428b2d05a62f440c9856085df08a409184cb054a005c00092c9271e4292176c1070d0a48c43bd92d8854b005c0558001024601c4152877b0cfe15a42b5872d05024e4429083a30a5e137c2f991c4854b048c9fa80170156048c03882a525aa0b5e3c183ee854b005c09181f30cfa06542b541f38246005c05592d482bb463c26c40178246000414292bf27da1afc00b4123824602bc16b88d525be07fc000933105de07cc140913326ea0a940ae83550ab50b5e09192e108510b1e5d986408567471c37386c504cd07ce29880af0246133497089c7000203fc083810500da01c448f81af03e61724159930f26b626741b3831b064e3e1454f8b3903ae34bc62842b3a82a1de41f792f702bf02c492c4123815e048c93c82ef000211cc298913302be0a96000804f015e1af41f4415f86de156a091c531000201bc036847307c602bc038815f10e61d3c14081af0b96173415982a5058e25a4776834513724b243a5812908260c5436c83dd02462e141938b4c858f14ac50a8d78854b02bc03882d7058e3bb41a292c90e96104c3328ef7054a3f3a163c0af169e02bc50a866f06de0d5c4e242b3800206bc2e482810a620f8c239806d00de057c439874f0ad23bb415982c7000206bc4b481030b9621cc3a780af05da24441f442ed92d20fec055807102e61d2c1ee8c6112de2e0a163c0af05ae2d3c23983e3058e17e420942c7800211cc037853107c601b40af88730e9e06bc2e482b302060a042b48eed0e9a1dac9a4822d07f602ac0578071076645e40b989cd07ba083463085330bf2162453785ef064e19c2159c569045a0fec8d68187218a35ac97487d91486151a0afc0ab0002017405780710766271c0f992390a7217bc0d782ed0b9217349c182b30216040c163815f041a225c483896e856717bc00080af1d66267415282b30fb23ee48bc943a8bdf3b5c15990748a7b290c974453998fe0acc6a842c78aba0b1a1d0c61d07410bb617685f9121911ce26684730a624d242144531a2960002293d3a1140513360008033015e01c446a88c3224a2acc1fd885109a911ce000803307c601c40368105020e03fc142847307f606bc26683ed0162236492c92c90ad2007c4778968899b0004142847310e61d341fd84cd01fe041403680330dfa0ec410681291b7511ce000828501fe041c0828033015e01c44e381af25ee07cc1f783e70b9248e4058899d08e64c3a266c0af029512c605990ea88e71bf4875820c885302bc58843eb8e1e44f21f4cb5d08823b3c1528fb287c7499c000407580da01d21d1c5690a6215aa1c3c77b0cfd0afe1328752833b18fc31b86cc819f0674106812907610086059889e8003033c15f80210efe1e2c33f80010ca245ec1208011086e0e1a010c021015e033c15f80ab0e3e0baa1a1c1cf06850e2600c895e857f0afc3eb80ce85ab210c94242bf819e0f8c31d83e909120afc1c48286857f033c1f183e9098e121433d863b0f060fec1bf93910482004415f83eb04250afe0578071019e18ec1208013255e00841f183e9098e1bd400883fb06fe19ec31e827f2722103c24284890eae10a42f983a3086a078410685370a7a148c7ad8557169a23c415f82d5014628aa214c0af019e18ec1208013255e00441f183e9098e122421b852687430e8414d43e98f061a1466580aa87c702bc01082ea8713033c33d867d0486098405780710c6a131ca078527255e0a6c00c83a10936084c366826685d722ec17593dc85f323046b94021819e234c05d80cf27ea033c46980cf0c7a033c17c80af256201c41f6822d099a4ff405980b92462045401080d300450be60388cdf019d086e1018215021905e626693fd05f105d63a693f882e70a6414d8013255105769d583e8819f05cc0ae80af02ea306c10d92810ab649e4067837902f20bbc1b78f94834f48fc2e6857882f308ac60d8379229a1d3c940927900e2156c8b683dd0bba4e4493186410482175c00a82ef062a0dbc0bc8843069227442b240cf82ea02bc60d815d043601c48b683dd034e0a1c06784b0868748fc0e28388834f05d40578c1b02ba086c940916d02e6069c1c3855b0686133c99084a32422124c2d586ab17e50d0e39c8494834f02bc0ba815d18360bbc038841104364a0493c855b22da05cc1fd939124c6149c23981a702824f04465421b815e05d460d817302ba0fec214877d0686086c1bc914d03fe0f8c29c8bd50ab60bbc1b782e924f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5a3b7c6290ede4cfa35fc829111e301a313c6a310e117fe0ce80e6885310a44d68357134510a61b78a9486db1b0435f435386a61bac484435380021bac1a990a906da268448285fe86db1bac1a990a906da28242148179135110a6375836d06a642a421489ad135617e419393531ec510a6375835321520db450487db06de10a454a8239047635ec49d80110b922ad421c436d8dd6189c1a9c6eb00020d4c7e089e50bfd0d4e375835306da29e21a9c6eb0ff20d4c19288ea93cb05e44f2490582f2241448e4909a58a242453c4c07800218a43394a79803e08ea3fcc45508a63962313d0a91cae309c3fc8a7902f2189c83649e5a81638fa1b6c90913ca0db2482c0651c7d201e4d685f913550db6403836d1412019c48249a9935210a61b7842894130c9c9a98e049213242440389bf06da26ca4f2c807000205e41b68a090bfa40a21a9d2c921523f04603880706a60db44f286871086446c776940f191246f2613c0011fdd1afe35f9444983703549fb412d825a0eba60bc1290629303e11687810831301e96490a91f822ad45aec80706da2d7254cc5d71531292e2d484949437113496343d39f0a0f2c55b439b86720e6c10641d594962c2c57783d31435072e0ea81cb041916260cf85888f9305e43e48bf180c224625f4c7630eaa1b925eac1d3039208325e2c68f01ce4692542c6d717090d865c28361170a2a141b189a0977f1d3c20b4a3f9e1e0c847ea49b7947e40ac1558fa6825304a44db4bad8ec61d54373436186ee0d825d0c0832506460a5bdc4fb1e290dc61b889d296e33c6c1908fe08bff17fc7e09028917704b409488bb062117fe5c285ff17d12d7e249861708ed2d761a989e4952b201c1aa8a94939f3c341908fd2933f06b47cf40c98eee0322484ca791212267a47bc77d11ed26361fd8061139d185e30b898c96a3035c86249f193e2280a30dc6170c3603325a7c57d09e12d36018802f1d252d263048e9e968b067459d443d887a3d3259dc06112e1297637783808c5f18bc22684532039273e073916a8c5f18bc80c47898f021b1452e436b86d627da1b0c361139d1cfe39f878891331d0c44c4b398ef244fa158c3ff05612cde8428eef03663d52537c51314dd2cbe8de919d245128ae2e885cb14552cb624e87b726490a86109891905412c9e2898f6294ff2d1453f4b11809e3372587c7570e9a1b92574cae926492bfe26f85da95fb4ba48624af58ebe1d6434e865495d3069424e497d892225f424a4adfa00611047fb4ab79ade2982553d2fb0d5e1a2c7ed4a9b8a121434813450b8a16141a54cc5cd0c812a4e85f844121451b5e9698e7d0dae3fca541c875059d232e27c88ca94e3020c7d24a5d86f6297202ad33900a90936193824c94df0c8461347938a0a1e4a3bac3750ee91ec618f87b094d7000455348b580023ad231cc639116920060008800866712fc1994a678a262a0a0d6c02f035929660008d3e9283000482c42fd80020bf20d0c0d90341248e3be8c4682d305a449148b9873217342e588b9053d126e121849a88d30fec4a043f787ee11a23e6c0190f99266e27c899a80c300040304a5391fa2bd2527c30d07590dce1b98a70947f40ac7ee87b11f4d28be9c693949457175c6634a238a263cfa510c49108ee167424a49f9831e4a8a4f0c9e113f20f341e98a38940343a41a447db8fb6280250ac03d219d280654d8aad06ea26a24fccb6f07b229324f0ca6517a60f2c5c349d58ad2290c09749d18d9a0d2a4e6c36f178d271e1b4836713f10fe61fc89c713ae0d444f049c786b60d9c5ad49c586b62e624dbc12d041926669bc92491f05262e7098f709313113c7f9429185720a424bdc30f09da0c424b9d0eb0a8525be03790df21d604ac2a3405ba1d614bc02d496382562ada4afc6c31b5125364dd8b1506ea2bc24a4c10b02060832478d267050d15863bd824304c21582453c8a704251e2e3bf878a916b23c445a8af6816f02c405b8022924f15a42b58517025d24461f78ce307cd24361f78fe491e723cc4dd4907960a15644dd48fd94420f4c58e48f78e06084a479c553161923c61e683cb144523be73484471cb923b66a483ee86e70dcc57a8371137d0dce1b98a9291b74bac27983ea8937098424d48d99a0a0f9a2a7c2250a9d234e2c68b0e919f115c71048cd83ca079c01a9256812f007404b858e87870f0c51a48cb89e63d6a152c6f30549163e26a91428ae7232c2b9858e91972fdc5f785910ae6295a464d0a121491e263c494050bb51f6e40387da9183113489646cb8d9617ca45dc3fd0419227e72a8451089e3962441c2170256147a367c6cf0ad1098e11d82390b92098a411c097033e11da3c9c0290f252086483834c9007187414d47dba45a27aa388c77f0dca1d8c38847d79846440410647118efe1b94a1587108ea715a4441474ba4be39aa39cce2508ae3efa395c2fb1c4e0ab453b47118eae1d92387cdb30fdd0e7e1d0816507fa17a40b2839f02911c2622b8e448deb400c22b8e348dd3400c71a82711ee51b7e4018001136e3aaa2b0c25b0ac1059614d82990ba20592350c0011d860aa47d546719d86110475d466f80023b0c15a90308cd7499c98281108cb73fec22790028c730f241ea83d714a518be22790288ac318cc31c9151056105e62b081788bdf14842b54561a4ce) (ReplayFast.packedGroup 6 0x2ca65948b8905c22dd2385d2eb233a0a7c38585809df72e7c77cc4bf172d228e2fc88a293530fbc1f285a911df1c1486d412d93524fdc096445b800240a2224c8ef08b6112483e4429843a10a2778d001205e3f7c3d88fa89ddf287458b83c715c925ce7108e350f6238c2270c01d09c225ca463c001118d3ba605a8b369633094c947493d963224f2773c637114d3b6e03088d50802084a58cc001252a2c6272ec6a7162927a61f789e113d236d26b9ce5d1ae53b66000933a87e700041f94ed384e23de2750cde104e23a825efc5b70b722f7a768c03902b13b3e33680fc9d9b39a41368f8a9bdb37b47a14447a11e41ec22390949d4b05641af8ea49d8f1404810488d8a1a22320a6c20b02991ec615587b0877b0ef47e548f7816a4802424c3fb11ed18661ef8848858b186416245d5809e1752487c3fd121d0be63a782f884930c84124405b8022016a0b5c10902d525160588944922b01bc48a414d83fa053242ec4c510b916362c68a5695ef00045824923a466248c34746b3910e1aca383c7070b9a469a53cca7914c529961ea83d714c9207e092881e8c8f2bdc81b8b1a8987191c5a043f7962624e42618afa832306441fb4ebb85c62c4a49fc001158a24fc1718b1a9d7335bca0c41b99d5a06e40db8e949d6b0b3c4b6820923493ace9b08a991b8d3ac65668a3707b62df25d7c0a314710ef61e483bd07ae2eba59bc151029e008a096c313025a0c42352cad30d4a2b3216fc2df166d393e0008e4f15a13ab67949051036a3b32755ceab07aa0f2c5784eab943a0f245264ea58242151a741c06112da23526eac93915972c4c17b8af0878737545b183c3159521060008840858b0b149fb4e1384a63bb2672c74f19c9272e4e58e129a13143474148779a1221da74dcfe5063e3f4a74cd04f06523cca4e5c325064e3c3a481c9cb06de240a709cfe506523c32288c129061d065e0cb809a896b43f425a86590871142e1388efc8a0f142c2838511204d0b7e70982de8e0f4e5c0cd87069d2741dc83c4e8f802a4db42e9936e9cff145c8634e7d839e071426a443d889e10f2737c33b073a084a736cb83098a256272ec3fd061d1da63a7876924d9118673684608f7f1efc0ef42e79ad60b9a72ac4110f09394e07893169c9342c4220909a8b0715a48ac85829c5711047244a818a3a2a0427b40f1a37a03c2714cf8701ba038421a46c78d8e15aa700cf5708ae380245bd367205903c645b940f0b9203c2543c1cd150d388e16492610595384e0db81b91d312a0654085229c171b3418593892349381e0da81b91e8938165eb82c894f329e46094dff9bfe0ca4190903c9bff3c8c18f8f409beb0c7c7924ded864240fa6f4c9a50a41379e291851d1bc7049c8c44d5789f2055c6ab4ddf8a1e4d12298cee50a6235f26edc2570586449a6e8c0df04cd36ee942911b262d36d67a284571bf91c1e8d393970ba61c1a45bd1bd281e22dc9ce82c89b6700f49354da9a88215926d3d399231204841a64d97841208040ef4531829e05442984d89961e0ec26bccbd70599113669f815921d204941a6425d84ba114c22684551cfd1b1e2b48517085e151a06dc0db0d8d197e5d9865f0425074632a81d09adf1d449bd4d638e9e4d926adc52f0ad1074621686ca838f07440e3820c9a930dec2b54d418fde1bc488d4d3f80264bfa699d1510e651a668c990e10d3249521d3c20d074e305a5e4d0e906992ed60d98ef88b074fa42c146978a1a1a5a446c50121790ed64468bc9076a2ed21d5d38d166a0eaa34bc50921750eae1d583a90d2e42aa697c5131e851636532858d14bd342e23d93f28ed31d5c3af88a68de32cd49c689a489df13bc378876899cb1d5c3af8763114d22ee45d831296d3342c6724add94762e241e38b68936b26d41aa836f15b92e6e28985011ebd0da652b80a312ed0d760ed8b9286af16bc0f0435186ae0d741b4835117352f1e72f845721050d5e1ae8b8d06ae2f1a687c6090c0e3eea5acc0eb27c10d765c28b6d06ba2d62684c32706363c82682c4ab0291338e38d8af699bf00c40158dfc8ccf199c3184c37812230da66ac0151d1d005e9fb80168f271b643c94cd3920a38da457c8af0cfd331e82d8e529973143438c862a996f115c79b4ca78ac62cc42a3498b850e481c95f898a9907394422b9052926724cc47a4c818e361c748394933a68224ca626d0050e324002623c001188d262e4c582871899318676184571bc126d64da89bf06ae26ca315c62b084931361a985691dda0d82623cf1d1e060ab47494c29800224e24c5c2871316478c0008a74932b38cc2288fea85a7028c4ca82d2984f14bc36594449813178c6a04aa18c124d5254ac5011cc524064808aa107922a42502ca95181228144f54c0986de0d9c5e84b738e0a0f925aec5f303252ad618f83291e3d2a565c28b6f06ea275a502c36914092a1e0a781c31846008a480c3d707a22a1a214c21f12010d862148b5d06c118ae835862a94f316446044a09850e0d4a4f2ce2b1f9926b62a6801e8ed31da4277442988520d82484c6530cf105ee5b9817b121126ae0008550920b503c48249a982520c4a4d1c4391f0e4c62484cfef286e3c5a482ceed086637442f6834a91af1b340c9425d91ae11442278e88849705e44e0824a82fb0974011417b82fa05ec6fb47f98252)) (q (ReplayFast.packedGroup 6 0x3b94134859d08f2030428f9141075a0a643f640c1821a0304000853109f2229477280e50a2a50d40c882ff015e03d49748b17004a2b3c1cf83c105f9064607285ff03221ce46718a388e7305e453085f914c5064639c83d9170a275c5ad819117011ce65038ba31816304c0c8c21d03211a4e08884c9054207c498e86930a461484249853109f21b844f087388dc309fc5f886e08e7300046da8acf13763abc09d874b035a1ce2370c49d15d245641be91408d830eb43ab8b0f27891a4e0888479054207c498e853109f203944f0839e8bff03941cfc001073e3aba1d1c66518110e7e66f8ba1178d0b1e0008179252d0a860f881111dca0a842ee848504820a9c291852100220b1c264839f045a4b7c470439f87de1ca43918b311c6d0b1e2ee8241002a004c0bc848504fe018448c92af073e08b496f841107462634163439f87de17fc50942a183e23b9415085ab054d0a860f8827f0d820de4208839f045a4b7c28f91410a46043406980d1022211e4370869319ba0a842a887ed80024b1456789e508ae24d2370c22d25be26ac368d2c512750e7e360822d08220de496f81f104fe0e7c290810d01a23b944528d6b22b20e8c5af439f84d208b496f8925021a034c77288a51ad607a420184f90222039428a856908f20fb41c689e9086e0e7c43285c90482009417e842510761e8436886e118c10bf60728001159e109441d87a10ffa0bf451a84570cca392c3f64a3598f202a499480831f8d27a61c68525114a03942a3875713d20e6477e49e9821a2294772813307624ba400b80250c0638dc072800114ee2c8c17d911f0f5220c441d866510aa1e8426c937921592496116810d01a23b944528d6b124716a4483c86d17f11b060f886c118ae0fba360c6c107dd23862b488758a5e38da370c0a9265229c2360c1f1114a09fc1f2838d0e0a16a486d8b930a420e141a683990ad214bc0728efc85cf16a40f8cee5022207c4153848503e20b9c8b69281067715ac4d588ca85cf0cec77281f1054e35f445282291ad6489c13f85af07ce154488b8001120e2c147ad893b166a249417387ef002e36241c2433b9dca07c46be936b01a209fc19d856b0dc21b8c36082c505411b0636086d1916a115c29c46c1960a2b3c1e1c6ab162d0cee77285af054d07c64528ee502f207c4368833b0bba090400883c3045a4b7c8b5841b1ad64d843a7843711c10f0e19d85dd0482004c00886d103e23b9413f83c3161e3b7c48c92af075e21d40bc8d210d861b0421c8a3487870cec2ee824100261b440f8827f070a0f0c43ac9e111c50f0e1e192af0c2a32c448c8e0b10e90f0e77291a111c629241e186a915c50cee36888a51dca0cec11692df06f207a48b5810d12464fdc5aa80f492471b7c465cb170d4a1aac944433b8da207c413f817906762c3c76f9213123227846ab876d0de91c3642988e286771b440f8827f02f20cec4f08d570dea1bfe000806115de2c1c48c82e115790cee96d89190e6e0e1408888a51dca13242d1855711c61bfc0b986bd234a0cec59a85431eb610d457b8fae8dff468437f8dff07851bfe36f8d4111962c12368c1f10da22c3c97083ef0ef23484361811109921d947d7893b000223ca368c17902221b442ee8241002a004424281f11dca27a40f4841112461bfc32082c728320fb417c870c8dff08b42ab8ee5114a35ac39186fe93d30fbc39487230992155c37f46d183e21b42436d1451a8a1cba37fcb3112751b462ab855100022bdc7a9851310d91a4e29d85ed0d261b420f8c1111dca05e42b592e10dc21b8c0f885dd176609043208011002a1324242847b23ca27a439986ff0e0a188c5828ae31737000437a49e98e46039c59880611c6d07c62b586e106fa09fc1a78e0303e1200e2c98b0483e304442b184c925c215245ce88650a5e200c4f489e10dea000458289bb143a07c458b48039dca4b6c90991a51232200c36f8b9b16092e76452854722823ca4772871325b6469448c81731739380e2b5837d25c215240bc856307de0f9438280cd00c238dc2978ea916f22fcc5e18777173227dc8d58a569737380c22b8b9a973b03945ce4f5382f22c4a7a7c27f22fd32f61cc851081eb4fdc65e80f48c9726143254f4d8bd210e27a5c7ef25c610ea182c32f0609142e78d850b1bed10ce21a91b908653c267d58fe120623c6c28987b09e0b18246364f0390a6396a51ace371646396c17d81b30fc20ca451282e11469338e7828f091e051db65f9876d17852e7659182fb005a2e72554d1b51551317e62f8842880b331c72d8e3714ee10140008ce29e830f2c5664f2993c2396a792c30f06220054a254593962e164c50e4f2388ee175c2bc4b738e5e2dcc39b4f218a263da2748ce911cb51b5636a8b129d23389c15482fa9cf733942a34e2fa43a084a70fce9104de387a4b9c9731c891fb67178e7b1c3e178c3f64f1fa50a396a78ad0311d2209b47cd4e8b865239de78d84571bed29ae66e8e3687a70f4c6a949e593ca39dc70d8e891d160ae453544758b3a11d42494f0b98860812784c2b5230600bc41d87a126f2000c0d98f4e9e0b42641948f6a9e070ca474e4efd85f62c8c016872b1c4e0bec5a48a76973b29dc17d90891c4d29a677288ec94830bec74f8e2685af0b5c1f24591974629042c88b9c91fb23f41e883cf14d1) (q (ReplayFast.packedGroup 6 0x342422b888c874714dc2b4433f867e38ba13ac2751e29076e766827704de38520b4c3a300b7076c0b481910a3e08a49138d15002e0df4970805b007a3b949b580d10bb2090467a85c90dbe0ea40a48ac91cb506462d7873682d3147c088801700b6055c0ed931d0a3e4b8413f93991dca22940b491670d821c320b4c4c9002e016c0ab8cab231205a421a81270a3e4e6413f81db263a28b497081911bce186c23b92eb1e0506464528ee502ae4c740bc84eb0d82214c22384490322434a0edc01700b614c40ed8d150a3e14f43bc8b930dca00f41a182a51d4a158a29ec05b0a62076c68a851f002e4b841f3803d04820a941af84930b9634fc9bf4531802e4b8402d89a902ad147e00b92e100b602ec208815713524c744f08e6089cf035448c84e71505138e72e8b1688c31d3c6e04411807202ec23043eb93ae08945b743a3a722016a152c8a51dca08a4152936a802f016c9c8805b09c60e8c116810d01ae005c2b5855707d624ea00bc4e3074608b40f4810d01a60344772805b257a005c208939919e91046116841b021a035c1f5874d22d63b941d786df1dde396a1f5cc9b0a59005e27183a3045a04340698ee501a207a495e805b07d6229400b85cb247d0fae1d184e3045a043406b8ee500b60fac01e82410b92052439543eb87461044271822d021a035c068805b07d6248c1f643eb86f208b408680d701a23b9401e85d904820fac1d885c91a8a052436884eb8a36124a1d1c4e300b6044445284c904fe00f41c283a30ad64cac935870f1e962ef21d1c05b070a09fc27188a51dca0e8c08884c9114a4e6465587ef1e961d4a271c05b007202ec271822d0432040412085c91dc235da271c0bb00b600e40bc84e3109e15c40ab838504fe09041a6874f0eae1d7c8f6891907de278410286f489c702ec02d803908c3040408482188757187414e43a38de64dac0688b3686772c1c2fc8b08854305e4405813b058d08863038c6c840b000457890d5162505c68748384825b023493740cd91fa2f641ed8a5081631ca43918ee6815f015c0b8405b81824c1402d80c1007609fc05880cd045a4b7c1bc916b08361d343a889190482172c2e68ca5025a488c102818b109e04546b580af25d1081627c82210542000410242a181763bba110c4870a4614846ad8e5a815f0974057897b0ad10816784845712e50336058805b018209fc06690c3007609042e5818b02f2018448c8ca51cc206540008b6113c2202c8d083bf07962b820f8c5230a4214bc69d40cd80b6030401d827f0202042406682410b9617340f88ca51a6e023448c875900c21bd44f081990b7e0eb48748ea283e33e040f886f5017627820f8c5cd000207c44f08ac9266e3b742df41f182f200045b082c71b6a04ec05d880a819b02c402d931c8163016c060827f016208b496f8379019a05ae2b5825c819b08b420d875112321d3401d82410b961734652812d090e02ec8b580cd270a1bd49448a651d6103360008af70d4a164c6f681791b0e188c79083ab0de219940f58df515b902c6066805b018209fc0b580bb13c202c20b5c0cd00b6030401d827f25b6246412085cb194a062c8d080bb206602c60bc80b1144643344cd8db4819b016c060827f03e21cdc05d89e10162445469780010b2502c609986f480b7030401d80b1019a016c0b585230a42156c11692df0a7a04520b5c05b109e062c06680b1018245ec2e5803b25b208b48a78115002e35ac97480bb0dee0fb4246847711b613ac975405b819a02c4060803b04fe0404084816b0a46148409592d925be0404059805a82d7030408480b125b24b7c19d413382f21bfa066c0b1018245ec2e585c9007605e40ee9351045a4b7c1bc8411090e062c427914f022a005c6b592e9101a033412e884f03160fb428a8132819b03049a8822d0076045497481dd25be120412e80cd07d904ce099839d0426243c29a8d76819b16c42b284eb09c502c6060917b0b9a172c01d827f019a2e4c6968919194a088429185210162062c42782a1017602cc1f288ed0e0a04c486d92e900b7008c02d856881630404084812b074602c48b6841107be21240b5853304090e8e2af86e31e15088606680c10442062c42782a107460972150c22d08221bdc6b5886d09190886060917b0b9609fc0668d2d123232945c985cd0076040408482a11a4202c4208884912c63d6c57b855081630e140588207104102c6110833921d202c447642a18182033408482a1074702ec1f288ef0ad50b9e2998c14819b16a40f8825d03e20332150d2df0ad50336392856b019a018486141f1890e030606085dd03e20a84088817905ce190434784c9090a180c2918521073e09040128e9101ca2b3c58b8e5b1c4e0bec1e08e9e85cf03040f882a105ce148c2908d6302f2177475c811104fe132431b839f08c217cc57f8568873f14bc5fd42fd8e3640ba0c8d0932122199438c8c1081eb000484a8f89212e42041d1908a818303042a882a1032208b420d874f03d20de496f81f101820444264856901ea21d429040f5821a1bd44528ee5125e219407a86df1d162b3a0c8c1f10542030498e853113c21bd2060c11109920a840f8931d04fe03940008693080608b496f837903d2106c3a680c10a46148424985690dc214bc5678b171cb60f0477e40c1821a034408884c9263a) (ReplayFast.packedGroup 6 0xb2c39a8da886730f5c01c81ed22fe09fc20f9305139a07640eb8737039a070c91f85c9008638142cd820d0ff6235437a83b7266e0ce41d447fb8e6e4c7c92a8a7b076e396a2cdc3d703da3b448bf827f0072381430d841f260a27340ec81d70e6e010c1078089150e166c98f92ef24aa151c4cf85688b37010c0f68ed1007227340448a8722fe09fc702841f074f235471b41eda60a48fc2e689cd03b2075c20f917f050e0e9c0f685790086070c0e6805107ae06a42e585c90072186c3fd92bf22ee37644698b37004604844ef8267237a11dc2cd8447888e24da2cdc8491de22b8c80287190b35234e05a89cc874f010c0e181cd00a2075c01c93370752495447c834101120e9a0f6c8d30e6e15e40f680011592320a3fdc0430386073402881d9129a00044248ee906e9107e4e680b5260a45fc1eb8043181a1a0401c861b139a070c0e684d505020a140eb81d90b762cdc47c924f266e1fec4ed841f123e192c1658ae311aa21223fdc6810e6e234c0f6800121b22c6a1ebc9cd039a075c0e187fb247e45fc021803907ae0a1414084d51d8a1bac00f80b50b7623e44a543d7a2fe27a44e680b5260a07640eb87370ff648fc2e68039136a49ac1af89c70d2e4a240008bf71ffe0f5c4db49e9939a02d43fd804300722a1c49d47fb8ff6273666a91888ff7152491f85cd22fe4c140ec81d70e6e02d44da87fb138f3b7c375827f050a0dfc165899f8e6a0edc37a47fb816a00e44cf87fa936b075c0ec804300724cdc9c683a924d62a0454390ca933f43ac96447fb816a07340eb81c303b2152491f85cb260a010c01c820d0aae493459b8a8701b64b245ca8dad1d921d3c23b848d0cfe133a3d8cfd506363f92398c3791d8a28b49cc8379177e280237ccb5317e5150e0ec873683db3a6c0f68b6a889b115c7f090310f623eaa1c1c3251d3508461c2838b04fe1132021c99f070626d4108876308020fec4e391290e62146c021854317d21be2398c383225207643ae87550416120424587310ff5271e1c189c70a1214040218d1103b200e487649c78706027460f8b571a02341c67387b10916348a1c1c09d183e26d420083fb16ae267c1c188d50eaa1d7439983fd1a02273468b4383933e2d5c04e8c1f136a0ffc1fd89c707060d3c4f2cbad13b50e0e3aa875d0e660ff41c18d01139b339c683831f0e3a4c0a1c1c9cd1a6a349c22b8383050a30e24cfc09d183e267a4e6c75d0eaa1ccc4f2871d139927966af8d3908ae0e0c1428c3e939b10041fd831f1651271e4da8d1707fe0fec6e6845718b6442c08382851b3a352c5d68ece936b1d9c3aa8cd8933f2d5c10583fb03ae23b2469cc8120a21c6482a47ed91a62c5a2bbcb8302f225621e2c02f0aed0ef601892f485df34dc17781de876f0ef41e28b7515a60edc5b543c58e262b241e283d116c5024604887ec8d333e0c0419306824746c459a81228753066434c83a893374b7c552405b80b60e2a20cc77d083116862d08c56883308b420c498d833e13d24bdc12906823e34011497192e22844506497182762a221c4c389186d259e3458cd692c723243ec825c929f242c1a446b3a23e0c9c3598836928f37c42494935864e0fd23f4c03521d91e763629120878f0304957414d99560124008814d039a1352056c0810fd21e744409197015a0f1c9b1492b850a05a2492c1d31a0a2f523e4c7c91255248e4538f4c921f1df43bd81c091fb013c89948ef807a186a268c2f709a247ba1bac9f706ea271c4e64375970a0dd45b648e1a5b60e1a46dc967081922ce4a3891a911b1d3c96840f99a6e03e2437c38511420e2a07cc0f903c10b9e173820c90d321a4212485da4924a72424c50d1d8d20867fa899f1d6d203653e9182901745dc39747fd920a04ba2cdcfd51ff23ff42cd90008fdb4a9c16282128fbb1e0c8e740e9843e028c074459186c616423a9d25b22151d2e2e685c926651ce639b92a721b51cd603092f111a91c367f88f0d1d6e21bc7e945078dae141c5fa46ff90621092378c1630aa6477a370d10b06a51b46063864905c62172365d3e525cd138e2718ace8d4b05e4102469380023e82347c1791f0a27c46708ab71aa6253c422461d80da442a30dc51706bd0c4628b8156802f0fec9708016861f0c3c188801d0fb917fe0bc841e8be72e0c1b38a028bb31764170918089cf139c2b145d982f22dfa2dfc1791f0a05e44f8835b1df23a022c9c5630d863eb22b9c9b5159d15c69c991fb07d914c603b8352874b22cc48d4055858201521cfc3a519a20e7c05880e70a62185495793f700321da425d45319c5248a21d2c65d277e0b421cfc61518821a3a17ccc6b16d10b7e19087348183030490340af8a6e02ba060d3910bba0a1413f9305251e0be43478241002a15c4060839f0a7a4a3c16f8db9000238ea1cfc0610fc50be6982828527220be42988e6085f31774120801504fe18549f38653260a0a14200867d073e0e9417c8212873f19f413f910d040249049c88d9704124f9c3298661251e0a142ee8eb5075a06944f08757090a2d745cd8acf1bda15cc471839f0a4115c613f855b01834c141429391080203022add28f099d14f62d781e685bf4a3c2008eb505f225c46dc82df143914c613f8bb10ca648c48868d9713c1147e5dc929922e5112629786ca887f115421f8e72888f)))) (q (q (ReplayFast.packedGroup 6 0x16ce74e8f1b1ece00047038a1c8b4338048538e0108b21b02278c6b1239a460a0d2d19d22f206945c842938e3618249b1887d21f2045c346829289db382416f8e4c89c321b424944c19cb60ca459143d5a58a1b0c479418983120b5c4f38b6703120f540008c0f17520d9c7f2418996ce279c52284c117520d3c0bc8bbb0002138454b837d171605840c4805d027647242a48be902d1138626083e513ce291409d83d504d200049a98f0e898329144f3837b25c22d9c54b813b221600049a986950a150f5652283d516cd111627c930b1d5110468858df687730ee450e42eb80860baa1c0c22912890dce287875a812308540484353808610420a6c0430299033e1fe80ce861b005427042c380861f32043c179010d07360e6804318a90abe9b98ca6854705042d9429780722a1a0afc22902bd06e61ff8b4482fb080490a80da811b4c7c89d4087a4ce0c3430a8c1b011a06e4668837303fe08a448889550c7e1c8c394817d25620a7404381110026006400e84c90b422cc439f84f10d2e1db42a8417d811a185460d81b906e607fc488863f04520f94151817d05860a5a151c61518360c340dc8cd104be0d4c143830d0c2a306c04681b906e607fc488863f19a2097c15789db06a608a41f2839912aa0b0c12b82a3260a499401e8de70e1a1a5c57b41b9845a0dca046d26322d6498c31f868f0c2a306c0468cd1061a097c1a9837304520a1c6ed89db06a60a1c121930524ca00f40888c57090a155c74c81b884bf05a41c0408da4c645ac31f861506e607f40468111090a3ae4343817d861a0b3c12f8253122e0e2c1a9408d833a18fc66892b11162023405c8861178a0c240be4373a54a0432186c66b24c6499c186868f01aa100430a8061059e13040f488a50c7e13242aa8445281e039c060800116720dcc66344c1891219aa186d267061912c61fc870c888b100430a82571bb6503c6e3856b0ad2137c73d430d861a1114264940f1c6d1116347891924c613040f4830d0962111424283e51add111634789190eb21d7c931830d0c7e12142228d6f073238dc34e84e78a5e38a2260c489061b4c1434784b123b20444186829523fa065481983e51ff50c3634792630c7e202408890df196201b40378187235a035420086150aaa130426991e11bb6111418684ed09cd130638284010cba13040738a4f1b8d06e65c289db0372264c51888ad147506e60dc8ead1daa06cc79a468f8c2a1a1e14e85bf802649922aacce5275a15a2258d2630962468c91944b1a4c612c4114855524ce489a2aac229116225141f08d6f123112c62d79262888b035454144098efa50e21e9d18b162506568a584bd032a0f4c95585bf133a442c036855487a7442c1e9819502de1b0c4dc419587a612f402e8445120a432c34389d50ad6442c0ca806f08121a3a222c17900ba11147c285bf0d6a01740bc84451f0a12c400084bd0c5d12c64f892c509611ad60bc89f10a9212c40008988888b12f41e9910b00de1114036887308121d3c2aa801d23c21fda2aac4370b9206ba258cce11df61b543ba44458962061a204ce8715f90f4e1e9910b02f21f8c6a943d380ba05e44f893a5088a3e14204855507a51026112855324161ee441387b510b6058c91084090e7a42cc5f143d382f211141e945558e62354a222c1791aa61cc40bc89f1156e08740bc89f100ba442c97093a519c24b2436e86b50aaa4e6c3dd844511520bb45f147e382f227c41b3836f1f0a4b84670473182f212f488591d500da4e943f192e10e611f8e0bc89f10aa602ec114805d1f0a089490587b9104e4bcc6b885af119a0ecc10284068e6305e4670916d0d4e35c20c4c225079649dc0c446dd8aa6482a360c44f1c11166e2278f448b2344cc14344c1a51e17c495a444d805a2edc0d9800d0289111e25187d8883f0a0488543e98ca21b721f1c7550ece1a121ebc6850ca21f8a1e0c85f19210d4653c859127710bf64ac84c116ed07b6104820103c105b6421890b1dd904860f38a1c815f313438e82fc80ab00e4982917f247e172c0578ab1194a076402a816d050a4a3c090861b183212340f68909099d07b698280af1562076491f85cb194a01548bf816d251e010c14281210072186c0e681d71a6e1724092814f042e43448e591cf0a5a111c71b4121839a075c0e18d37011a010c01c81ed024a04848e586c083db2f5c011867925ba308c76f886e82db02bc91f85cb194a015455881cd03ae070c0ec8d37011a17348bf9305008600e40f683510b762f5c7688023041a4c9c54388a102da13dc87081a486a31bac0928127029e493c86883ad0d2e344c98f893706a23a6c5bc41eda47e172c0578ab103ae070c69b81ed024a053c1d691770ad507b60578ab1011a48fc2e58ca500aa07340e1917f008616ec14340afa2fe27340eb81ed015e0ea61428ec486734ef41f183e8815f0f5c01c917f139a075c0f69305247e1734940873121c215ac27c80af12e6113437a40af939a075c01c81ed22fe1cc41d4833924864c140ec8737000224fc72780af07822ae44988ae6815f27340ec81d7039a0f5c8bf81ed250215ac92680390e62070c021841f041a02bc72d441f939a075c01c804301122a1c72d43399c4609fc76241ed87ae4c144e681d903ae1cdc8bf841f03da09fc19c8125029e4cdc1db86f500c2) (q (ReplayFast.packedGroup 6 0x8748ca425189360a1a0edc479097502b628a8b34801309a48858269015a0004076802f04e209b4004826f03b6481c13a866523064e2c4188aa11c2e045c7069353047646746f988b9071a0b7c70841db815a002413880ed0002076c16c8275230620dc41a888711020cba004c26d04e203b4056826904ee00249038e1e8013076c70e9183106a220441b888710761e8441887d3005e0004134869705ae31c487b831f1c120bd416e85c11c9a457c05485cd00124384196825084ef02b41368e1d04e203b4134920704ea460c41890f9022e0c747169353047608e42e588b900264e1c276426d815a09dc13680ed04e203ac1488f01000209a414d81db05ae481c7cd42d786521c6c343429b805e460c418883b022e1e8499493791eda3e448ce838d07320b7c7bf4271815a09c413b826d0a263c0401e85090a023e6430d8f9684e309c414d85131c110a6e01e85090a023a2430d8e8484e302b413785131be600f428485011c36186c70c40ed81da09a4138917f1bdd09c607680ad04d209bc8bf8ddc81db02b4134917f1d4d02b61348317015a45fc76140ad862e09a40569207206102b613886e905360c5c7be804104d20b5c01582b5230620c441d8837106a1f4c3d987a1110e220405683730a1600f48af85cd0e361b0487b8631063e17042e286051fc21ab487081250ee60cb4128838301da0fc21c1c7a12272000a1b9c44d036630ea138c09d062e0a6c13482d7240e460c418811704e23eac45a837284e309a411c80130476172c9a9850b062e22e414f82710cd62dc41c6869e86e7460c41d87a10056019c994432f8e3643dc31885c50bf61ab218bc45705350b5e16b85130a150b5e14d803d0a1214047bd861b1da6408a14dce430522142c289829b002a00ec75082d91c8a460c16b88350b8a1a24346868b110238c471e8315071a1f947108c890dd20ad487b42d984d2481a16bce430522142c14d803b1d4209a470785130bc608c48c18831106e20d408b879110e2221c4408e210c0e38e48ce823b071a0b7c71888b90dd20ca4360429b84d208e2148c26926a509c67b78e3104e23f8211fc27f0e9608fa130c29b1bfa3d142208f3b006e013c0398f0f00c200041308f470b363cfc072829b1bfa041c88582811e8a3a5c13489191dfe1994017829113323c1c8bc8f3c8537115c7a2426184c2166c2428f3e84c3098414d8f0f0002122474b893901d6499c6fe429b9e863c3c00080e5010e3c1c13084891d2e00bc994828f8f4220ec12342618b363cfa105c373231e13fa0b2c01d01fe05940b4917e82cb007401d92e901a603fc06b80d502020804104917b02ca17243b0820b108610ec6bb421b803a03fc10d816926a5086e00e82010436105401d92e9024a034c07f80d701aa083c104917b02ca17243b088bd1086223421d84048437007406a814b00764ba409280d3041e082491f81d702ca17244769135117908561c187b084170c2405d82d6840740747f58ced1e25077e7229031204a1e4c78e416581fe45fc0a1c01d12560a1a052c9f7131e050c4d0408582ee06d400240438106021200ec01d00861d6c6814043a29600741dc8457186500763b387550772007404e8043014a4c1433f914b183e10041fd86fb08ae30e41908c24814b00743ae87670eaa1d8c1fd80a51db619fc24483e2814b05e400e8b5700020ee4130824308020fec3e481df050e33a408382b91a8619b4560401d87720ff41ff8401014a080c1058f1908820a6c14c84c90bae00740b283171a7a0cbc695420b8802029466887670eaa19fc1fd88d48407452c1ff83fb070a10041fe80a5264a0ee4130826f0002178c3698cd108ae319c62486651f0621fc30041df87f600041ff87ba814b08541ff83fb13ca086c0bc80e5042a0ee4130826f19d231fc01780a513fe330c6a840a598fe020413082b900020ff420083fb1a72077c9a68d27051e0e3c3f58b3316421e7c1e580a483bf34e463f83fd0406082c20083fb195a077c0d987e114521fc4512421b842a086c1dc82d908820ffc20083fb22660e940278d3c85b31d9c3aa867f042a499c10dc261048610041fd82871316086c16c42158772452c10a84571859085613082b90e660984121840107f608543e4828526b91cce00083fd08020fec5a343b987fa1d9c3aa840107f60ee468e8cf9246619fc10243b98eea357c13087751a3a0ae4000875d07fa1d5420083fb15721f8c55d87330b5e0ee23f1c77504c20ff420083fb05722aec55c8ac50776357a197c3fb08020b1c000826107fe0cbc2ec8ad48f9b0ab442e935682ab00d428d81548eeb1dd404e8d1d00020ffc1fd82151a9a1eee5d68272842b1d741fe8767042a1d543b183fb229627fc1f2936b0cfe3b6a3bacd1d000209841fe8401183e327469a8b5719f20ae45198ab8849b144c126475b87fe0fec4f2415590be055239fc0d10e7b437c885471786364bea38ac0ab0e3d13c67b288b3205507ee194871d147906ae28980310d1a046c278918307ea0ef438b8715106220dc10e81ab022e221c62c82df25f6058491a86b71032207440b880f03f621e419a807d0c0a0922398c52509b11b760008e348d87000480146c1856a1a5a35ac6b5036e06d477146b5976a4252358c4950926131c24e46978e362222343c4f10b8a31b2335c68d1fc1) (ReplayFast.packedGroup 6 0x35d468c83cf0606363a0c0c50d013a0b7c0c0802f285236bc24983cf030735d42208dce83030c1c38d85490a1a13e42dc85b503ea07bc0fc8741076a15ac23189f317c2169452a813d037a1f0c3e087b9104a06040c1806500d20d3c4ba8aa302f24b845f18bc106b6102c5cb82e11c262d02231c3070d5616d426484630b4a2e02231c6ab0e36152423144b78c52028c4c1446383ea07bc0fc89d712b228e45d28065027a48221dac6ab0e910c1e16f83071b92114c6eb430785be0c1c6bf83b51b6e14bc1e78d95067613e42b143cf8a5e128c5ef43b585be140419d84d71b2a216423c8837048e374a19ad36909ad0c1e16f84411bad0b7e1e783b5066a0c1c19d84f90a02143416f83311b5e049c2318d75100a14bc2e984390e0e2312231c44306e3456c62e42df85be0dc4242810e86e316e42da83b5060e020c232884b0f420cec280802f079e12146cc8d0d00020dc49868c4f03521fa2183c2df060e4e44637445b800231ea1e7c3b5060e0f3c201833b192e10fe2298c9e88071424a1643cf860e0ed42428c8f1b36142419d43b585be0cd49c88cb285bf0cd418385b507760b7c1da8513079d0ed61838335076a0b7e1dd85b90b6a322c2898485223e32644188837022e20f4435846b08ca118c2cb8c7700f6180c0db829f190a0e341cc82df18f90f3e242911f1b1e20dc0da8c868777323c6c183b58a260cea19ac30708f6323c1da85b5048e143441b886b0b2e06d419a43b588fe367a1c9c5b5048e143492e43718106508488c8bcc867750848959182860f0c1c244848319e2360c235883d1062447c19ad391021d0cc6286851319810c1e2448d0d0002122495885b90b6a120c25b8af91162122c8fd430380022d6214ad37121e23e0a0f9c3b516da2d941dd8b7c834324ec229843e82bf29fc4b582b7002d056e35f8674815702ac34241338d7227da00bc133154a05e45f9801702be06840ad415f844a27da0adc9f702f2005c099815b02be3bca0d0c36506e1057e41387df00d249fa0adc001160e0bcc53941339686005c20181a102662bdc0ad834f03e5056e088815b251e06543028fea82b70a040884133802e2d0c0998af70342050c129816905462652099c017168606840af80d504d2100c036806f020a056c140928f123204cc8f58a1f21ea06544f1838d21be3ddc7ec90071e26046419083070faa282a0d0c1a102be1814201882d097a05e414a82c9160a000452b88e513ee2fcc2038fef0eee209c451856b0ac6203c97c8b9902c20c0c48f8161000247c448c808704863fd419883350c4a4bec34686bb221d0b262a486eb0aad0a5620181f38546384c12983750ac607ca0afc29501aa100c0af833b12320b2404383e7070316bc696433b81aa0a0459f42ef810e11ec0cb415f852a08a406a826d02be2464164865705dd057e11480d504da0a540d0825304aa14448ea82e526d605a40af88771c52274c56689c500024132172c22924b6041c2dd429581aa2cfc140822901aa100c48c82c90ebe1d443ac829505ca0e640a1806d00de437c18b812b0d3a2a0c30286e706ea159c4d642e581aa0b2414a89190eb2066411483ad0252437c0a141a18766068417283928343100c571833b076606841c0839387260f241e88b7c87272c2c1e68acc870308a406a83811eb24dac09490de86770cec1e78f40867728741e48a3685cb035448c82c9010e4b6a151c9c513ed005e5a18bc3045a03541368017045a4b8488580d522fe0432136c3f1006a00e40864017978627dc136801722160a1488588730ea20a0448c401781aa08b40bc810d054602ec00b89911552155c2b5845a854708b406a810d12a210845bc82a307ba250a136c26d069e4d241c9426d82f209b458393a10d0d09b606a817907264d248b5916d0cda0004030833b143a2c2440991f1123209b41728ad68cdb155c336439387264a24343c0010cdb15ac78b43bf877e27e2169c061059a2352139c27305a625921cac18f0729097e36c8f1a803b007412f466b803a1fe21f4c01d07d10e2600e83888cbf00744bd4097803a025a02dc01d00b518c600e8e7c8c2f00744924605803a24aa2fdc01d124502c600e80b082d300740b4439b803a0e6a19fc01d067d0a9600e82a48bd3007465e44ef803a13ba288c01d0a21178600e8e6e867b007419e45d5803a1da22ddc01d0f7d0a5e00e8296838f00740e3459b803a197a157c01d055d163e00e8c168b1b00744414129803a04a20e5c01d0395057e00e815e8aa7007459d454b803a2f52285c01d0c2d039e00e80e689ff00744b744ed803a2522270c01d114d135600e858e893700743eb4343803a0d0a226c01d1661014600e8050887700742ea4405803a225a200c01d18a1052600e814887ff007461143fd803a17a21fdc01d17650fc600e885687c700743c743cb803a1bda1dcc01d0ec90e3e00e8d6a82b700740ad4383803a1bca1b9c01d0bc104ae00e812a865f00742dd432d803a135218ec01d11790c5e00e91548433007410c4217803a085a109c01d0425083600e820c85db0bb42ac855317d90bb64fe854b13ed0b9e00e82e685bb1634967897917dd0b668bf82390026138214dc0771c6d0a468858e3684ef083c5954275844648aa138c31f065237e422b8f2684df0bac885426d8d6e09b488882ec84db))) (q (ReplayFast.packedGroup 6 0x2469a98090819346f406c886c812345b408983e1019202443bc8729000245fc11c823b0026172c14f88b5188e33b41c58528812316bc11c801502260f8411d85cd062a004c2e5829f0b920044903917f012237145c9834d063a46f416c4091a40e0e040648113240e079439287030e021a54048917f221608e4009849323b61caa048c7570742024416741e5a40e16bc39741c192720bc453a40c9a2da032406881c1121e076690388008193044c1f080d122da2b3c578823b0b9608e4009829f019229d20acc4571c61032690383650012098c41791bd07ee24e44dd8b1315f6018c0644113a40e0642068c0bb01a1034e6ef8b7b268903462d7822901a2435c0f2875326d50346068806107c205e48b6811309264674069411380c205e404380d3a3e20812068c1d902264dac06b80d501a6034486b83e102b21ca4391844d1c6d05664529353247e28540a18b930b920c72089d10b00da08a4466806f03b2044c081837302b213e40e283e122da06a4197914b09920bbc2498343233a2e4c890882113b639fc7d741d98b5e0a9c3a98ee4822708a405d91ad06ae16bc11480bb02260344404811100de46b419680d7166e0d7c87384a083af075c2a141c38222044c06b8194837b1424289850d1ec106962b485308307000453a8b1305e62bc20c0c061246105562448116824f02f405a81d300460c5c09588e6822f1dfc0a3806107ad043e0008bcc8213072430b410185aa394a01cc1010072049c08b850d0662015464c4101824e040401581a50072042408782df08fa06046e981551b1d0606212883710d620c441e82df0b6a060c2ca8d950e3a11ac6b28cef19fd042609381010056069401c810f05be16d4084818108aa110c41e885509ae11f40ec911f1b2a374c41b846b10d633fc2cb81a915610606080802b0dfd042616f8cc103063322080c039024e0404084850d0a020cc42018c5d1b5e4a1c3f4804b00920732084c1010072049c084818100aa33020c0c2df024e374c087803102aa06f2084c10105be0424018818318d20b7c01881830072375c019803103060b7c220923b1afd04260808039021e0b7c0c0810900aa32fc6648c1d09fa219c65d883d0882509465783cf19650606229810980aa3312080c039024e045c16f8ca31932308428684fd183a06944338031000e46cc6398371087e318a01cc127030200e408081c3022e0b7c6518c9f09fa04242208c628387043c2dc8107186a00042648afa8213045c21f4101821e045c64c810718b900e60c08127022e040408481c30a1a14041988c991b5e00e430d41c38056043c0d28155030606f623e8d8e821300ac0878403034a055422a847d1b15040616f8cc9020211546e4410185be043c08b8ca31a4a00046e9850d0072040408485b50b6e06f46db90ed0a2e070c1738b0309d22c020dec2df1ba614340158334830306f40c08127005204d419882df0b6a109441888550886136c0ec84571bad0766212883710d6043c0aa8c1d1b5e363c6ba83cf1b7906f609a8127021e0b7c1988031034a041c634815508fa312a0d2c11705be328c64c818390d230720c0c135024e043c2dc85490a12148c2648bda82ab4f64a124127821e045c16f848708f2328c6458607284a211c41e8859106221f488f8c6f02aa135c6498519024d055608b82df194613e42808c93024f049c8b08c8508b643da087c117191e05540c085011b32144c894810e8303055408b8c8f05be36940c08c4f0056060c2124181822e323c0aa82df1b4a0604087911f030720c441e94250902360a0c0c117191e00ec0aa82df03b2015410d81050431055616f8da5022e323c6cf850d09fa30746cc886710d620f441b9425084a447c6c1802b021e023c6278055024e1cf208bc15505be369408b8d9f0e320e4a08bc155030606046cc81ef1b36145404e85b50b6e447c28983bb106220dc2be87e7000e045c4438beb1a6214bc1908c5925f635a40de89f48307055416f8da5030236640f78d9b0a2a16e408781270306355415a871b21e6360c3f38b4f1a6214bc18f8293034a33c20f7c4531b41060e0939160830300bca144155860e05540179429084a0cec41b886b183a06046c284791b5d06061838155005e109441b886b183a0cec0c08d8f030607e20c0c30702aa07d419d8479030216d45f7851503de362a0c0c59d0b4a060452b84c7099212dc58241f5805e109441b886b183a07d40c1847903f336f42298dce83070f3c23c818283eb00bc212883710d6307419d85b51b1e07d46c5851517de168c5fb41f5867607be2298d90837b0d8c2ae81ef03f21d041b88953259a112c94d41818b722f7c26e8bda82ab05542018155060e060427c85b90a26142465f812703ea11e46c590f30e3606f20fac2b5037b45846ac4181805e1424a148daa82ab06040de82e109f20c1c2dc802f2852144c1da842302aa11e40fa8cb321e60004654415585c235b465d81550b5e16e42da84790992168c6c2898114be028c879415585c216d460584430b4a13240aa8c52884714bc25585371976071c0ab43b58b6a16dc60185a317f90dc62dc85b7163d07d60de84f90ac614cc0fa831085c316e42da842317cd07d609381c703ea00f406d41f58b7216d42d28be0837b143427c8307066200bca148daf024e0dc401785b90886) (q (ReplayFast.packedGroup 6 0x41a4a18418383c2060c3c181d88383442c6bd8183838205e40c14277a2fe2022136d40f0341095e2d4856a849702445b941c18382000457841c18002070210dc269043508de134800905d21a5210dc6950011084643984ce82db3bb412d816c834f02441a78345043608441a7894d07ce0edc000900319da1b641308b85034e0852108c23704220d3c12b92ef1b46092c0bc834f0b21092e10d834f068a08dc12b894d00020844977922f04964704136410994f60422136c34f098e334a12bc24b046e084433e867b069e23c412d86350c76235a125c23704220d3c340817511e2096c507922f033218eca22830b07624efc9574237869e0d141fc421b869e086c1b693ec84370d3c95f4211869e084490392be84230d3c1a287da811b18f4046420b857a090c3c441f989e63bb48a041f5941a29b448e8a8f15221dbc54541f3810e47c20e4c0010cd1055605d82a481eb055c114826c81db14cc2b1405380a61dfc0aa8801257e03b41428e3681db1dfc0aa880102f20a6a02bc0550a41014e26381c9003600640298ed1052e32aa029c1f903ea131c0e4805300ae05e459e940f041610c4297855f01da152c12540ed82aa121c39b862308fa1dfc04e867f01da4c7c8e7864d0b02084465280f524aa20040f986f481eb1cdc0ea82dd01ea1bd2108c37f1549082e26381550efe22ba0e4c1550efe36c433f40bd817a02d40e441f9898e503c0bc8b3d131507d6263871083af27841f788ea839317b4218830d0045071602484ba824f05e40938590835732343cd930c82cf08bc1064153806a4a1c318815281f3151c2558276819300cc89288c310a2032206fc4551c6500e601c81aa81a300e48e140c9865a2aca048c5af01f2037c06480d122da1c4c0d4809102ce1cdc696819107c20e1c79288d513b63c345338fd282cf037c07c81c9012203248b68167260a3c94258416781be03448b6863d11a9024607c80df01920244068916d02ce17740e481c511aa01842b08633067a491c4e841c9a4a20f8495881e6838b03e49c281670bba037c064916d260a499493381e71b8a004400a8729039216b40eb83150bae274415983750389075e9c289df06ea1c320e4c9a510860d2423986c90c26075a0e2c0c91fe23adc786870d1c66091c4d28455106216b47f68fef10aa1cc42b2416781f2037c06480d122da1c4c0d48737172634b40c883e1070e05cc46a9385038a45ec2e681671f3e3fc47868ff51fe618240188a6719723f4c33189a51fd63fb423e868b04163fa20b3c03b0392210c1a48a0106ea059c047852103af169c27b41c9934a16b41ba41c5a70a06a46e2882106ea37a41a440f981be03448b680f927221cdc0e288d5099e0d0c7d041c5a7221cdc0e781c507c2075c06f80c9012248fc11b8173092a124c2e488f7094e0dcc90d832f050d049e027828681f31deca0f93a681bf16bc064809101be1d4469686571ade0724093928b28224e4407c412781be0324030865d0ca603448b684cf1b720fe47f540df8b5e049c06f808d024e18f406f41c98e0a30aa093c5af0192024494682531726358c1f0896c81bf03242d7809101a245b409383e10392276c06f81f523fa46f4597919d251e4a142498257021241a405e90ea83eb133c6dc906720ca3fac0f2c66503c3000458940dfa2da07244ed812707c2032404880d10e521c8c073896d04aa18fc31b80b10aaa17ec9648b2f099e037a0e4c127019216bc0c8918d01cd06463bc880a82e317746e341278b5e358c39b80c901a245b489089db024e12249484127824e000442080d9206a32844cb41279fd6044e73693911395037e8318fef0002036649c84c51625032606c80c90ef6037ca0f867e81bf034426393ae81b343fc064c09104fe0a148b680df0b5e064469683e10192123424a919d05962e3c86140c981be06441f085af1726024413f80d9019245b40898dc5024e0e141a689a50b5a15aa093c0d122da037c2d78d2d012209fc0c883e10926467416588d5019237145c980d918ae0e141a689a5223615342788fa71d7e15ec813411381be06441f085af1a5a024413f828501b203448b6803b128645ec46182cb0b922e3c08980b502e1037e068916d260a024413f8285019214f41f08e832186034406c916d0b5e0324048827f260a14f41f08e8324ca004c30892250e461ca41428385033a049a06cc0c901221de41be80d9050a4c142ee827f24ca4efc00a80df0c7a16bc8c6853d0c220f8439192252186049e2cd8e3681bf1de4068916d00c235cc7ac863d1d05036606f8091019203448b6828504fe16bc39b8d2d25e2036439a81e1218638dc26784a30926072409381d307fd078639b82090402083c0f0917b0b92430c089c6171c6d036669682cb059e036439c40df9a4216bc5c940c9a722044c0648d2101924e440c883e10b5e044c0eb916d070a00f491f91030422173428e85790fde2f2423a939e81934e442d7916d01920e140c881c5039e0f8408981d701a2124c0f281f5002200641ff805110de186c5e480df21ce3c8a0fac0d1272216bc0eb8495092645b40648d2d02260e1c01e8211166e11c426740c9a722064406881e5272216bc0c880d107c2075c8b687791a5a4bc42498495233a032439a84cf03df128c71b40c99a5a032416641e58c624a1a089c35d1119) (ReplayFast.packedGroup 6 0x481404881c100aa14842918053148504c60ec8d4f090e00ec0bc847d09124c7c90283130e3e02440008055067634a409f81c1068614840988d78827f00040ec8d4f00a6122497784c70676066498f83af03a600ec12085c902920244189871f1a52121c05a818302f211f402a86611c92232c27c8521026234ec8a08d7921d626e476c839314ee2c8c09f938a867707646a7848702f21224189871f012201541f3833a868705e41ba433b82f2078c8e9837483b3353c18981790912076438f83748627353c3ac83b50ca6502418992550122490c030817900aa014c1db8261200633b47f2914b0de90c4e0bc89c100c20d0c19d42a5854a0c4a1dac3b503a60184328864f02f200ec4618149019238da1dac06102f22704064833a87431a041c384871a590e6e17588d5049a0de40c642df858e0b7a090c09d02410c5625e831487270b1c4e44303804e0c0a0e1c4bd03850c961928ab4858f0354163438b8dd6141a074c00101d1025e06a85d88127024c04b43818a261aca058c63f01610a8606a82a086eb00044264371855a2d220e8c5c903a10db68048f75060a3f5a1b2d14b22164a1c02688f085f3145417c435d9dd63ada1adc89923f10d5e126934885ab000416a892c818b017c06292e6868f0934439434587ce02441f24343806605e44e141d980c2076219ec4cf1b7202da19dca6b21850cd65f982f717850cc67158e4c865f0004196d3a916250c7e000893c831b00040c6422982ae08a41f84315a6b6065200cc0190022214430e88c306590c3629592670002478a180c24d2555075e35383010306075c940807100022bc41b392c1104e1ee41858939109a1bc463a8b0d25f22b62038c0010a9201c449c830b82f20afe06a820480e300040728acb00e221320ebc0010e2628741ec813b06160c3403282bf07de0984655928715e21dc40eb8844857f060c000837f0f020afc2a483d50dd90afe030818306fe1e0499192df03fe1c4c1f682bf061a01941858001143a04ec56c835518ea0b9c08c801f0f6a32ac943855f10b62c3472c844124310c36614830b830605e406a8307a5c20812180c00116290bfe0008b150306000417f838516324edc17580d5105e4ebc5d842ff83060de406a80011272000456c89bb159e147c17f830115ca1a9c2e78b1685d703540c1800105d60dfc1bc818d96262c5449c8ad9031a26ea158c09105610bae06a82c485bf000476589bc858b00046ea40f58b52064206ac0d501ea01841628919048605e40008b13115a2c5207ac0011375035600089bb03060b7c0b486eb01aa0b7c0c192e1058a00042af8e29060e331a06ac0d501ea0adc00b806101aa000416f8b3f143a04f4175430786b62342175c91905d60bd6a078b2285d713242d042df80c2107c48c42c580c2060c2ba800115b10b0e56a82f715b50ac600086468527093421040dba1d6008c06d842f26be12ea12bc60522fd0936302914b045a060c11d917f0b92044477284c9041f052471b407580ea442a090c1350b1606d40904203a61217e453c41f9820a02cc16f41c5a4b64bb20dcc04f038902de3178e3b016e07e478940b7a03a02dc28b901722963fac36c841f1eee0c140dc40b7a03a442c1428feb0db2107c7bb8035016e0d7c7ec8305202d06e605b8fd8829b0b0c17540b783f23c4c09280b709f2456a05bc1f91e26049401b8feb231218bc30d8c91202e406c34581b92076226c41c82471d7a01540a680b683f3442c1428feb026a0a14101901d0c5e0a047bb86d3050a00dc193824d0a263f64107901b03f2405c4b38b4b113507e628a81f8841f144c35981b98e32499480f41a59c524fdc4d1419d9a1612e2089c63f0c6e0bd4242847f0b52168c17981131672069462f853f1dd9044e31f86370e421cb439382f50372121424585a90b4618f417982570e26067462f884307fa032c0898306833b1c4c396825705e618f42d185a908fe122c24282f5037218fc31b87210e4e0ac4162819d1b460c2c32c84b5041e0a4c1838e6d247e272a185cdb909de0c1a162cb191c264a2ca088db9058a0f8c183cffb1d7a405c192874485eb1cb4a0e83f904ad0bce39382f30b5216f2179c6eb0c6e18fc12b872d08320bcc36689da85e712142a9862e85e32ddc1a38b8284af121412b801f1182415a12bc25705df463489042e79322055c08c42e593c22432170d25b0206041c52382e485bf437c07f8128803f0b7c72b801f035d0b7e22b906c85b30004030942707ed0b5607280011c9e060c56889b32542063456342cb91b2079a159d40b28250a9e0b28114854b0e6c2c7429f8dc6395214dc22926b10a5e52e838a819b033452941c18fda2c120d5c99104c101c60d5877f00e2473a0d5c77f0c6a473a038c63b00e100b601681b50355046608c9267196e37ea08ccf37052e3a540e08f2f08ae37ec08c910a852f07047978f3708ae37ec0838441167a3caa149c0cb08e507062278f36823300bc79c8f37050200dc78680010cca114c2208f331e56013c58881c108f2128c2238f35086a174422485250a6e208c79884ed09f644948c19355004620c42e2811919e5070679b8f39005e3c34332828108823cac588804f08a63ccc0008f2d052a4e2c24b87d9086a112467d4183800229d40c181c100020bd449c41c1830600040e090b883b3))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc4f740c181b6481ca0b8653246218ec31a827f018225b41cc81510709051e6a38a06802b036c3288147240e48c400a8b19070900561b280db0ca2051c918838501b606342ee9391048200549038651246205d4009809102d62bcc23f81e7048a51140e8837d04b905ae06d8651028e004c104817d02d5063630a917927ee2bca0c3c01124c9054636682530825004e06d863d02a2481c009827f27220116903837f01b619ec24281b30ad615a40228c270a41004e903828501b627841f792070bba09fc1208013078e27bc37a834301b5054606d815107de278432d89e107de05e40008033143a398498889bb04c204ec567415181b6481c1bf80ab8f0602ac1eb40db82a2036c14d9207058a0a1486141518536481c1bf8379031a0d9486180dba40e0a1414d847b090a481c0d2837f030e09441bf8379031a133c2b5856910ea14840e088f702a2053c06d4187830e498a0d2c29b058a061c14d84cf092e11ec2448485034a38e46f082d3106220f48d492631c4106962448c61055220f414d818726c2133c24b847b090a38dc2a888b708ae405404191a908ce11947d586030ade069429790228553122424288310552115c123902c8553115c76141878536133c23d8187055248a41d342d3848e3902154c29b0c6e133c0c3863f0912121425484ab06e60b4c048940d0baa4e440738961143a1bd463086a10552233a1b9ccfd0536133c947868e8537181490341c5817601b403787530206071414d837312290d96142920683a3174c12d81d085171104804418786ca18fc31e877d240e0dfc12682510836061c2b4856b04020cf42d48d331ade10b4685828a86cb18fc31e824d240e0de41bf872d07be094413685690ad60cf4058865509be14848c98af4866340cc38289e085d710a426642d58ef24b92163c2c700d2019c47f42c7924201944d341b3836632d4128863d03660eec00084e284a306cc126825084db0004175832c84a306cc8a5920706f206342a841bd80023ea476082a9200106ce3709267037a17740d9848504b906ce0d9923f0a4506ce91f81b2837b1e048a6820110e617740de85d10bae183c31a83fb058e371c6858a0900b210e429d8dba837b45340ff8873082e177412e848508f606f432084cf14121c8c91f852304a209041cf85db002246f41c5826700c21b244a741bd898e09b44c541b3837a06ca163c5d10c26183c87e896283672bdc36b8bf4830f0e6c0c140058f66144c00241538662110c22b904481a345044d28eed145d032625c847d0975025e0b080d08067025c01992b5030e35dc32884b9009244ca019cfa1030233ac4ce81a703020184342877b1aee025c3408365019200040a989dd006628740d983ef1f89061e04b81871aed060604b8d770302061e7d08d8102a6025c48d8d77224a267448183a50d8a00dc20f921e806700cc4ab41819aee3e8420f803700c220420a9c0971aee01dc0a98181012e35dc163803700e63e84940818682a733ac7d083cf012e35dc1ea8ec505aa0f4c0a943d5812e35dc8ee80c9058e0f4e675832713390f3e3c180ab1f4106061e781811f410f3e04b869301b1054e0a980c9887a2a7a019c053012e35dc8928033017e3e84675806110be03246028ec511a90b1e7d08d77006e025c0398061037649943408e4e830f35dc04b91dd153e00040308a1d037604ec1c988f5136248c475d40979f4200046bb910b02f2025c07f81050176018406a8a1d26b610040c392df058e1bec09d83d3153d061e7d08097016635dc885806d00de00044648ceb133a008c4ea8572812f025c1ec8d7700ea0f3c1ea891f26b5025e6bb8075079e4aac0c3841f26ea267404b85fe87b335dc03a83cf2556061c20f9375133a17fc04380979f023e840008061058e025c9ad8aed157612fc7c98e75057211047c743d599d635dc885849100de2324515809912fa28842c983cf9aee499c4648187133a1254367892f0e9e289a16acb8505aa21021ddd14b0aa1054e42f815285a31e04a0a41b9a2f20b440dc43b58dfa033c26a420d841a04ac4c6437d86fa15a202bc057091d0e86324944685e7358c179888c867705e4293423f847e004474743258ad2007a189d305091d0c464458b8484ab0c9443b40a592e20292107c9b9221503b607684ec83c7144c78d41d98c5240c20e0c1c109c64e446558385049a4a1c8b38a2d02ae1cdc5c98d2d0efa4a4c234867f120e124c8de84a3065e38da0e0d391070a093451692930ad232ac1c2824d250e00041889167145a124c0f784cf0f064c7c38f844d24e222fa09fc77d10d904c619083292081022e251849280a700ec0bc83131a9e006c0298079017e022c24483a1263e1c7c1f783af10a6449437a405386264c1438f931f0122006c0bc8d4f08fa01543308487270a014c8a58f4f0262078c05782cf029649541db900519be343c315413180a6452c0bc801b1a9e00ec26382410b92230c0e9820e80a74c140bc8d4f08fa121c00d80550cc2069c7f48ff502323fc401886071971006e0ec8183062600ec05a81310036008c0a486bc8037353c2438053027e07642638091000200ec0bc8055003609042e48437258a2a4c4658a430a4104fe1898d4f0912076401d871f016a060c1a1813f0293008c12a8678827f07640008d4f090e05e423e8489263e) (q (ReplayFast.packedGroup 6 0x4d240008b1d137e075c5c24081819a0d1c3a6910b00ea4d24264801700da01bc0bc8081090a11ec0d9936101fa07144f687d904064bf2040c107002e01d4085910b099203340408b15061a01bc08188b5035e2e1467685cd22620c6c62386711f5e249c1f8840121c213e40d48f9d035a3f8a040c3470e9a4d2400b810701ca1b5c1ae856b09f203b42fc8fab010203f445a8c9481fb3fcc885801700da01bc242847b205a07144f6811706a103b636b8017020e05e4589830d022e25a2066c179020e005c03a80cd099203b407e8905022e1b5c80590cb174d045e08b856881db05e4083801700ea03344a680ed0bf2499c45a40ed820e005c264807502f203344ed8be5120a03b408bc41f1dd903b62b484271801033618686d51fe503165788ef311462c52053c6050dd5025606a81790ad64b843b64017826e042c081910b00de01b404380e5005e005c00080d5012a029c212883b0f4202a4001807b0352008c14c83ab02521bf41d684ed21d6158c2b492e11351029e885809502f2005c06a84f9027902560bc8017026e042c0818107221601bc036811708f2021c04a84f9050a1bac05380c519ed029e885806f020608a204ac0d5000200bc0bc80e5084a20ec3d080a9000601ec0d48023075604ac2c685890b620d5c3b64017826e00bc0858103020e442c037806d022e11e404380e501da109441d87a1002e02548149031202a4de414286d70dd60b2419d8bf90c52304a04ac01709921104229900b226206ba00bc10b0206442c03784c9002e134c21d40178216040c083910b00de01b408b80170a2a146c2d58137005e021c0768425106e221c04a86cf025e0df436992e1014e1a2c35789a91395029e1459022812b042c0818107221601bc0368117002e145428d8137005e03b4212883110aa025436985690a4a181405384d904be0462053d0230db23fb204ac10b0206041c885806f00da045c00b85150a3616ac043847917f204dc01780ed084a20dc4438095014e093420a8b850bd2107c5b889cf08820db2053c0cd014e054435786890d1619ac1cc8ffc82a343741c282e4814f2a9c1f78a3e812b021c970855f0712008c0948aa70c7226a451f4017826e00bc0768425106e221c41d87a10216040c083910b00de01b408b858b099212f40bc80e5002e2fcc2b5856326e6025415b86d325c210ec27f812f00f602a405381a9105a054431483db06b62f0a0a8c6ad0d121a2c34688bb1fb503b6081910b00de13e40a8809504523aa204ad10b0206042c09580ed012a437a0a8c4f90206442c0378229229104f6183856a826f1324885806f020e040c0858137000204f209bd10b099201bc0838103021604dc09ecec30ce2114c269843b1d7d04de083808702f2442c142810b020601bc03681170992035409b813d08760c1c76b86cf0ae504f637592c51de904de0f288fb08a610ec77b41178992021c2498117013212742bf870a822f13242498099093a008c0958f5c81f73adc7f881b51041038e0bc80d50df5036e31e88e0818b13e400081e510262c9a061c0912692335482540c195660a1a05ec703034502ae135813d028228e2050cdcb1149023e19c831080e3023ca18406382760462016c11d0059003e5f98977002a2f0c19a8b0516f227dc4bb8227079247d4414888f10561eac41387b9098a1ddc472836700ca09d406284d103ee030c1b480a102fe024409b8bf7001e056c52c86a30bee19143e8401592ee27dc00a82eb00e2055c4fb8bf314ae2de409d806302320dac1aa8aa517324a845a186f90c92082c5bc8a5713ee04ec3f987b917da058c17684b280e300540ab897713ee0bac5f98a5716f204ec031811906d60d545528b991dda4a841218b430df2019426280fa80c704ec1bf80711549005611580ab0456266c5f98269002a27dc0488bf700c613142fe8b79160a0dac13e8c0681574a0420e821b124101c600a80630821015e0ab81eb0231011639d87430ced005611b815e8027004c06d804502ea030499a805701b60114029801480af02ac060807101b6011450780130c7618d41c28057017a061c21a8cea817b1c3c0b785452236032c59a80bd1035015e0558071070a030402280db002618ec90381790ad215ac2d580e3288a45a412d844900ad038e2b4856b09be015a055c071008a02ac06d40c180e2011406d80130c7618d4241801501821e0c0d9846f0ad24efc6df84768183036c060817906ea120c022801508fe038c2df84a081c7036c009804500e211fc0ba819b0b0a4564317407181b6045c022c0db002603040488179240e19f4263804521c601c4141940f02a101c6022816b01b6061c263867b0cfa18ec31a80710bc21b343f7843516b901c606080db02f2131c24481870c76481c9df80e30cfa004c02290e3033205ac24286350cf619841348385275a084c0c98b5d073a10d40be818d00e20a142a8418d86ea40a422b82851c7d05f62ef83850da6157c224849b039e188c1f98b79169a2dc4212927b0c0101160b580db030e11ec2428013012218d4263867b0cfa18ec0609207068a0dfc1bc81b30ad215ac2aa84e102fa4efc59b804482fb503c133858322e905ae24484852522004a0a8ce3700020e4c76c81d7162d030606084850912036c3298013240e09fc9c881ed059d030606d92070182) (ReplayFast.packedGroup 6 0x3948f180cf004a16a406f877901d90096068808102f20074501822501ca2c4c5c183c9080e209c3dc84c9019e005c5f985590282153c6b3818517fe05840348b9f155605a40bc805723460e4200ec4c9019e0094062801d020e1de4043856326e6247c109870507220fe40488157023202860558132810f033c012810712be0bb400f805b8f3a0fe200ec025010e005c02d8025002e0074050810b004a005c00e86c5010e033c3bc914502d20d3c06280810eee1324068834d01da2cd42d7882d081a20ac3e380f9052e3b7c91b82ae8217009400b801d010e033c3bc834f018a02043bb84c901a205e419b80ed0b5e121c416840d10561f1c07c9213067e29a207cc1570b16033c012870506621c941308991015606245bc8a57077e27da076c087019e009412540c5819e009404385a9018a042c06fc025010e005c02d40c5819e16a426480d1004a021c00b84bd025e03b407c882d018a043409480df026d04a6249830d02521edc8ce4137810e0094067812f003e03b408685a909f20344389801708fa3fc47198fe90056109441b886b0b2a15bc7f6852f209904a6249849d061904369648324818b4b14062410b8ef2092a040c0d1019e00940438179179e042c07c84c90b5202041a98a2d09260434094812f81ea2812094cbc10b522bc41868739093a46745e887b706662f2a086c0250216033c2d480f9010e005c39b89a900b5020601289eb01f202045b78eab0216021c00b82611352281402d81188217033c048802513d62f0c0ab8b6f0282005c0688e7681f3024406740ed819e1de40128087012216a45b940d182f2009415f40cf804a0c2c0128087002e05e4068834f01da033c08583f9179e132448280f8821700945e940cf81a2042c1b38b870216089407680d107a2039426480ce8217034401283f9099203b4068834f120a021c00b8a0701ca03e63148a7681db0344076802515e103b6a248ace81cb05e42f940cf8c52033a068c01701ca3b94452802502f2132407c80d11c6e1544a0780ed0dea0fbc1f3829f0706113411e801c81db0024012801702862402068c0d1004a03b458b83cd15e103b6012801701a21bd41f7815507862c12072c25701c903460bc80d10992005c71b940f0012050c07640f9802e478a072c02501760b92068c02507d612f40bc84c905e22dba012c293049a005c07c8287045a03444528ee5071e503c71b824d002e0344452822d1dca0e3c07c8287281e021c53b8001045a005c06888a51dca0e3c12680f9050e503c439874f021a0c040728cc705f606842b9856923c20d241c887fd25d232241c6802506e2389a07cd349002e03e4180808702f22aac0c18a750216201c0ec89ae82172ab4546836f23c503461a98017099202ec12680d10002060c50e8acf050e26ec09d82f481a30934180801723c638dca07890501a103e60048269002e45fc0f48262810f004c00b9207050e021c264809ba81e331a043c0170026481c2ee923f050e026c04380f90215045e676902c8217004c08593490842005c04d9305045a05541f6838d0bba05e4320860326c23b94452838f021a14b49328025010e0394520410b8026005c9038287013605e4085894d0246035416f81170df5048e2a891991c6d045e1b38af08217005c00992070bba48fc143809b010e03e600080131c6e11ec080848503e1026e094856326e6004c08592ab010e005c0bc812f09124d8423d8485114a3b948bb8587022e24441f3809b024603e208bc0171dca4bb408b815713c206aa097c013224104a600986eb0215045e97682dd0379042e2b5810b02f20942085c013020f15ac2ab8a05003d040e6f58672819f005c25e8777019e102c8fc88290c86223c0f987090ce503f629b856281db29d45558629155d03461438360819f0e8426191f8814f41c47f8866520e5026e16583ee812b13ac2b54093802623c203dc51305ad00e6190803880eb0c9c78d406d80c220440d388d4802f01b42a4910b014e01b4962806d221601bc00b810724ca114c45a406da216181403a86eb221601bc081810b01260fc42af806d080a041c2008017166e065c2f2807b035213e448f82cd25c203943528671005e2032049d10b00da01bc04a93eb00ea1bac04a855f01da040c00b917722164b8408580930f3a448417983b50689024e375855f22164b8400b806d00de040c08580fd0252437c04d80930cbe11e429083ef01a1026e085810322164b848bb80fd0252005c08380cf122a144410393de812b01d407686eb22164b8400b806d00de041c081810b0b7a1de404a809b0b6211e407e819f0252245204dc563002e442c036806f020e040c085925b062e11e404d409580ea03b437585bd0ef2158c88592e100da01bc083810302164d6407e81170c46025208bc5330d36083207ec3ef04a9025604a83ef139503b603a86eb22164b840378103021603b407e851101c60d141708219206609847f28a6f1fa903f6081801722ee442c08586fd076222ec2e681ae81db040c00b8075123e0b348bb910b25c212f407286ef07d6038c264890501fa3f0c06783b308f24bf45c3871901d903f61a283b715bd03b65b7857707422c92040ca4d02762dba03ac179010203541028081000201d49a48b171376075c56740cf802e442c083810302161bf40678914819b))) (q (ReplayFast.packedGroup 6 0x2e002819500d2005c31789890ad215ac29783a313b6002c439814d0ea250ec2408520801708b40e14005802e0342001c00520a6452c00290530006425400990990052003473484792106020c36180570f42027a001c00520a6004c014809d001a162c00582610006218c00e8492800700148298013213200a438c858b0e6e049c7c5800320060024885892901d639a2001c029048e20d4440883b0f421e6441887d3001600148298013213200bc6ae8269050a400c7348001021e03ac020878d00fe01f4001806b0b8206c422a8097049d002e002905300264264014850f013a162c09a84930d6a06b47df861f0132079c00587190e6e16642b68a3d23b61302014c06d1dc5001601a8029000a238a014c03504c200c40368ee300524254287842510761ecc0168085001639a2016c035064e0982014c06d1dc600b401a826100620034093802908f2420c04180a9084a20c441d8835107a1ecc440920f0ada02b40778145035216c43898369220d03be016806d1dc6003423c9083006a098401880a9084a20c441e9371092e0d3c09381771cd201dc26740ad823a046c84680ad208102a601a851304c1015e425888500ad01b6085800c80531454014908c805b00b4848812711d623f4749402da13200d4130800d090a122435a81e700da400c00681270126133c01a8261090a425428784891dc611ec841834f00024c8c20b8415005a15a43a88201211a14bc0ce406da132024c00684bd024e29344898a61044e0bdc0814035869e00d4054806d213239a409380551dc6009c0069003050e000407580ef212a03cc00e908281e7049c02a8ee30c0e4de43d088850f1903be09380551dc639a4006847921060c0c24b91ae80db00d4734800d00da049c02a8ee32006003423d908301060a3c08740a98306400a04fc10f200500d601a812723b901b62429094806b442c01a8127083e0ea40369002801b027c84c800d260a3b8a006c0f32106400c843809f21320004049800d013a00bc0778083091e02a4089879b24c620f47df91a90932045483e40f3a006027c84c848308fe3b8c84a800102424e44130409fa006000406286210c962c4a006d14b1cc1002e079800584c2447c41887d31076144c0188327024a425404f810d001a06d484c8005077a150438c800b0b860e0420f837706c6093c7c5409fa23e20d4440809f1dc64c1484c9087212a07248014125824a09845379041069e049c014809f211a3b8c09480ad0b4a107c55882f88253286c8434125821a0494130800d02510496086802f024e0f040968125208104b61a790910db61424667871682534264361911f106220f4289810d005e049c23c908326e24e2c24b89fa813f0034093908720060c9c4c280ef018a256a006c327069e144c0499003001a421c077911f10761ecc3d09253112242547df811324c50036094800d0002027404f83c4825302741de809f890a1ad2014c0291cd2027c079d14b20a5027e0148e69223e20dc44388310fa600c401b8505023a1a2c0938327126a1ebc4b38363083e3e2c5d5923b20f900a601480f3013e03ac80140f380ba0434730409fa23e20ec3d08127013e1b0c001409f82762562014c11d0252414c88f883110aa1364292883b0f321ecc014805d0a0a0fd40a2813101aa3e2c11880410f0e027c0358e611cb609a4219810d0106128c841409f813e043484380f3200504a60bb8934824f01a48014125824a00f440f91888217005c0854115907a43e400087ff23520ae424b940f1f15043600b8ee302170154130911f106a22048018001090e11f4244909521064d0c84c4107898e031207dc09327f5038e04980e281f322e412040ed8396124a071c5a9227501de0718053012605e403b92ef224a00dc20f812700e603b438a871f00963ebc2b4892f0bd6124c8ac88be81db024c0bc807725de449401b841f024e487c42f890901da069c13983750ce103b60bc807701264bbc8928037083e049c5ca80730096217c484810d003e17ac2b5892f22b2145c27c86b102320dd407d40e5a4060312071c093257d037e28085131ea1035613f823e81a301a405b40cfa51e0cf2062c0930d0102e61f790008127499c0498013018a177402982fb0172331c0008485034e287406781b5247e2c8a067ce71019b115c3cb40c5812635da05cce370127481c0498013281e23c2049c0b9083e02e4049910a8173131c00980c51b8618f473080b913c10316328863d0026131c91883ef0173069c44f40ab84ca0f9a034c0d500d1021e00b8111083e4a3c0ca4081802e00ca034c01700d204440bc800116261a94126822d255643145a881c3258a1cfc06685f920ca42d42b48a430ffa15ca034c08100c2060c00b80870156503c06b90fd0906020400b8087030602aca0780d700c2509c096931704b201a41c9800102f22c4c4bf80b921b204040bb803b11f22baa05cc1831e9e02ae12b8286810f020400b8d76810301a407f800102f22c4c00b80e3016647fc13782a124ce2baa034c06901760934000818300de017495592c5068e1d3c3b581f90166280450e81791376087456c8573162a1b548c24069802e213c116818b071e09340c181152556000496283470e9e0a1ca0780b925d2478446f4057802e18b2012c017022100762e38e5a802f02040688017003a) (q (ReplayFast.packedGroup 6 0x5e0028958801b001449c400b930e0016002825700490016010802d0016001421080330f3a2812005c03308420fe2002c00b006e0024002801708b2003201bc42113c100ce0028069001611447194007806600dc0058073009e01f4025900f083e3df42f3807f1b0201dc01f833d0ad215ac24b85250856001c418911f00923c6c28d902c8093447c1238f1b00aa3b0a019c037001601cc027807d009600cc6c080770092449448f81bb01024bf419e80c91a1619c4818857b03723eaa025c07d0016360401b8073009e1104025891f01024bf4005807d006e01cc02781bb1b0200cc03b8049224a0212025c07d006e002c039804f0882360401980770092449402581bb01024034042c33d0192342c33890110af606e47d1404b806e002c039804f1b0201f42208fe700fe012c20f875f0696276c3a8875f006e002c039804f1b0201f47f3803300ee012c10886c719da3c42040c0330016360403b803700e6012402781db099d01fe03e800b006e01cc0278fae8067002c01b8073009e00ca03ec037001601cc02780330016360403b841f0ab6002c6c08077065d01d677693750ad101be18f86a7127d01ae04992f0801301d46f2807d002639ac03f9183106220f472d806f281e000c70a85e300ea379403e80131cd601fc8c1883310f601ac71a800906b101fe2848e650a2609844778a9480d7238c03e80131cd601fc0358e670e6e5132035c0751bca01f40098e6b230620d444080031cc211e472f860700d501fe03a8de500fa004c7359183106220e401780030102146c28a82611cc61a2c03f8e25055a2a842fa879080ff01f40098e6b069e000c03a8de51cc230f414480391c8e035470a82310bc61f3c303807e8103399c03a8de500fa004c7359183106a22040018e3500021994666407f88f2397a03ec6dd1ca201f4130807f0a260c9c566407f89f201d46f286dd00fa09840908e67230620dc4438e5100061b641938ced0dd6259c28a8e6280fb1b7472880751bca000c01e86d9272239ac03e926b09f2460c41b8835110e220403f8e67287a1f2a03fc07d007a49ac65086dd0a36146473286eb2236501a03ec0751bca00bc7288e4706364e44735868d0a82399c03e8e630a32396c98588e280fb000c36c85010a060c142928f1f1c2901be03a8de51cc2125c251806e80eb01d47288e61002e01541308003090e12247338e6b00e31b6403840758006004c7358e35000219940298b1280e31c641c0406fa6e2397a036c017099d01ae4a08e3480af024c98f88e12276015c0718c6480af024c03586190fba0e1c305931f22761dec40092ef018a015c3898b4d08f201b4372914900de315c2ab406f8126198481590131f4e1834315406d8122015c04985a90ad6352410d8ccb14ea0294623406b81261dec4008093257e4c7c89d88e100ee16a4632856b02f645244fb4057811a121c062405182f20bfc1ba403581260672011c021007645ec2e680190046452c2e488c3017e33545588089006a23b411782a4806b103c71b8551005229ec1e580be805338dc86181090aa1008e00c8053004209b200cd17b0b964c14010805500a6008c08c801900022c4c86c848708fa029c01a805120c200c48e8883121f2015c0148fb880af014c01d8021233e0ac4558405180020794110905e806b008498280230032014c0008b1321b2121c01d847d014e015408c917b0b961c64830803123a220c487c80291f72467c07c8841064240e2014c0010ffe0adc19740198046478c0118ff30032113c01440238042008c00c917f05020302014ccdb016d008e8bf80210076230c02a8053050e00d402b802300e200a424390c280530fbc9c285710052005416e811700d900a62918521224638da011c0b5004200ec029805522fe00d402b81dd270a0a1c46181d300a2008c014928107ba45743a7808f270a28044d2852113ee15ac0bd4029804200ec029805522fe00d402b828711860d14014825321d20c240a580ab076100a64ed81230051015e143800100ae077405a806b11aa210416f825306aa0b0c499406b80024a041ee915d0e9e15cc5008253134a393c18f85210c460dbc4fb405780c2000458980bf20d24ea201ad17b0b9a17248bf9305004200ec461805500a6024405f8071156200d403580b700ae0782035c0910112270414384871a5a2e4c834826700d623b41a0816680db097c5fa406b8efa030c19540578042024401d80bf017a01c466a917b0b9a4c1402a889d016e13d40008aeb01be285c4fb4035812202f466a84bd113a13d416c8ea903be2fcc5bc866300e9008600b800b006a0084088825726920fe444f4021806a005c010877d143209da010c0170016044412b803b006a45ec8bf8287068a172c12982590e0a329401040358016005c0888165006a002c62240358016005c11682a7004900b600b800b257100a615189f7171a0d545b64025804a002e8a58069002e002c05b401d8dd606442d48c2e8017002c48f8195002e50ec005831521de45dc890819508e2005c06b91ff003a46b4005910b25c201bc0bc808724ca49bc1f786df075e2c4c819864a803b002c88592e100d2005c08280ff016602ec05b826f21be0654095808121de247c13c943b0902034c290912103aa0b7405c400ba216020400b800b22de01a431783a3041d) (ReplayFast.packedGroup 6 0x21a025c0071bed00ce15a8de0803740c400387088023006c0038011030638da008c03300220314263801b1a3e10da019c2390037014c019804b01f60bfc00d404b806602ac07d806f13b6001c143805b0189006e0038033009a03142638e370aa203c4714852f281e44341048051000e38dc01980fb1c5214942a8852f0126006c04a8e77169a3aa422b842502ba38f2024c4571c7100ce0258007009a031425e801b01261984019845f009211e445b8c611c6e1544384806700ea436c02b884916861c6403582bb17b901d62b5856909f201ac59688ce80d70ab430487a880cf0b6c297806b0ad101260f780c48067012c00385510126124c02580930036001c3848c6100ea198402484f90a3639dc5a680330dea115c8c18e39106209fc04186072716383c12485391c620e640b9404980ce012c003804d01260fa42b580fd009210dc296932b1cee11140508b7901660ca437a4075800e0a1c062920300cf001c71b804b80961dfc03a4051893a11e42c2404b80a2012a02dc4c70135012e0038287012e039400d8cc70db2012a02bc04d0efe02b2013c7ab04e9006e083802700ae016c143940f1c6e006c17d402780ae02d402b940f00ee0314033866100ae01ec23c8e370002009c73c80831f0600bc9c5869910fa13e40d4883d241e15b404685b0804f00043308067004e03ac4cc8443213901ee03d80cd1d1901ee02b8cc700ae069c71b808d0002019c330802f100613e438c866680cf015c0498007018a0a1c263937680b701dc02bc0530126016c02b805100f600bc3308493206240549c580670d31015e02b807b005e0a24330809300b612442638493069e00048188d1b202a19bc30380070006154471b8df11e36078c01c862b1fc21c4c4328379279901ee0288ec280af0144761809300b6015c0288661092600bc8188fab15421f34033c007035215448b381e280b7041c062847900b6000402b849d013245e4003827f0e1644342a88e3701ba4b5a02dc285018a11e4028902d00b619842a88e3700ce3eac24e809922f2139c38540679d8600bc3e68aa1035212b47a4405b812640c4028c06100f601ac0284057812622d2023c2350d221f3a022c399061e05cc45c823b25420d1201fc5f90ee6157401f889511561d1a01fc7ad0f7a09d40fb91de803b0244567801d14721de403e800501222dcc2c5882d0002003c1d9801716de028c3e2882b080e0d3c02d401d807e0dfc002801c807f015c01f800f07be2b3c00080910a920ecc51c801711ba2d9c5468b83043e028c0c780670bfa03a407b87a70f461e943d5883f0fbe20543e0889308ba06fc02280310a1a10941cb839510620a3408d827b008e1e1a03ec4bd007e1a0c03e40798a26311a007c0db00f2004c90987050122003c1bf82852066022437a4079800a0b52007c091000a484c39b8705009a4c740c181572216020437a8157221602e403c8ea9134a003a05cc3291bed02068858005007e020405b80091c8a37dc24380331bc102ce2a580ec8163021c2d5808a812f024c38a408d8126458a03dc0930e3d01d6049880080df4a7c04991ce809b024c98f404981261e2a01ac1b703f500ce15a807a801f09c40378002800b024c0198a9926c2004c01a8005001e060c05a940f250a0b4410280e102e1003e9c88033009202dc049848526c200d400980050dd6003c891852f016a10e4008924a801f4e14290800e8093001c8604005806a0134049803326c214b425580e10166024c0028048809b00d401980930026013405a940f00ea06cc3c28097002602d404984a50bba3acc05c4075806a004c02680b5281e00cc2ee80750119025e2ee808d81261904a0c84ca80eb121401a8013009a02d489185dd247e17ba026c03301262a649b0817100261b840198093006a44bc9b08013221629ec0c1807506c2478a01ac035000202ea01ac0931626004c01a80bb030602d4129808c806b024c009804d010e00d405a8290806b00cc0499361006a1774a0c404d812600cc9b080130306018405a80c3006b024c01a8dd1012d00ce00981130c6e18fc05e91e70122024c05a80bf000201845898a1d009a0324060928500b235842fd80b10efa4e4401985f9260a1ad42d940c9812601b452d404d812602fc00991e7016a18dc31f804d0182030e0368180809b01340308d610bf61df404440c180c2024c0098035012e102410240bf800e38dc04980870026479c05a81130c6e18fc05e92850be2358467285db017e084c07380c108c208548918a84818318dc31f801323ce02d49428ce50122044c0498087017e039c2f880cb01661224424923f12c2272c8f98a36817f12a42578312817b004c17740b9802602d405c93168177001c71b40b9802602d40b69284816b001c14340b3800e430a01ac65d01c200d2056d3e3077102ae04987dc8153157400f406f88ae0022002c00500dd00d60028034814f001406740a5800a0cb204fc00504d9025e002819c811f00141e0400f800a003a00ac0050029023600293a8811300141624087800a0cf2042c005065d020600282b280ff00140fa407d800a0bf203cc005058d01ce00280d880d300142ad4055800a0152027c00511b5012e00288c680930014727403f800a39b201bc00523b900ce002849e805b001403c4025800a08ba010c00512b9)))) (q (q (ReplayFast.packedGroup 5 0x409c156802f1f4e363454d9029270247447ee88370d1a221c81d801f2296115c71f40098002015c3108495000248fc00385cb0b9238dc0298a2d23b5000e01b84f900021434032804f0006023c0118008800700dc286806500020174019800280cb000454d8ec100460ad48004003806e13e43108493009e115c000866f0046000a027c01700023afc15a8c651ffd00de00080070a2639da019c4792185002600080330011008e01e84f91be20d7c424401d82ee018a00bc00700022b0a007c017009e001401b800f0e0a436c7e0400f803a005c01b809107ca003c7e0401d802e00dc7e0804f000a005c2a4803721b6461c1bd837f04362a3200bc0910002005c0ab801d01423c5a00ec017006e007200bc017009e000401180051496124c02684a30ce1008e048804f000a008a00bc03701222ebc00b404f806e16a4027801d803a15aa027c0910b52055c01b800122922de2011c0230e6d00de04880370002010201bc01302ad002e048800b182601f45e9804f06ce2e1a005c00b098a00da027c0910016024401b8091009e1ddc03e8bd2809f019411180b7000a024403e8bd3009e4b9c2688077104e07dc04e85491b26051c3dc817f0b5604d46e28011153901f6048822b2502107410d8aae80f7090c05a4077844a1b2a008c011016101d600880a680e70044052401580220052037c011162501b6008808880d7004403f4069802201ca033c01100d1018e00889d880b700445c4403780223042012c011013d004e2d480051726016c048806323e6147402a84eb002600944d483852206369a012c011012228b40028495006e027c0f7813e802700142d480630a3a47cc02a84eb1726004c04880250efa45342858a2d03fe476c2a391210ad1009603191f3012216a428e800500aa12542758013247e172c5169189004a11dc253821680c7019c02d809100d6008c031406b8022027c02040638022019c62b85a9000a1254035852f0abe01b40208011000a02440318619165e0212035c06718ae001407a856880cf16a428b80911bcd016e002931c8027167c00980050e6d004e002801100261394621877d0112016a031c01100020b7c50e894d1bc6018a02dc09123120102009c7030b3e4bac2c2834503fa1df48a680131885015e236804c8083001c73b83270652478c37a8029169a015c02280d518c20c9c8f18013223e20c441d87a100b6390c45a8f7d1f560104980813911d1016e88f88310036115c4678e0f0a7208cc78286090bc6189a02bce77064205645b84053802229ec029801100da12ac0594029800e008c8bd85c90051014e251808680a30044036404d8022) (q (ReplayFast.packedGroup 4 0x11c71840178a364c2a00ac1cd038e003e002800f09290046663831b02a5003e045805080170b8c32487f500f60af2004c001159d000e0378001800e000c00280550016000400d801f0012251a005c00300aa0014000801b002a005a001c005001e000400d80072186004402084bd000639dc2438063005222dc37a80af006a002c02d803f00410046000801b000e000c0088c61056a0ab437a801908ae233c6188045007238c200cc00100360ab468d88b50072013a001c005069e000c00c801d000e2e6a00ec0030002006c003801d1bee390c861848700e2390200ec0030002006c15580070076115c7d5802d0002024473b83230039000e001802f002f000400b402f8002006c0038015856a1bd2001c007002a000400181e31d5201e46448457005d000e0008033006e000401880030096460c41d87b30632115c45a804f808a3f82025cced1d8500de0bb8001000e00ce29c8045005f29bc71840158002012c02e8011800239da004c01f1be20022001c00f000e000400d90c3005e007c71b800305d2005410d812300a2004425184eb092601042ce806b06fe0a1a017c007003e000400d90c3002e38dc15682b50dea0fbc02985c90ba217c403393bf053a233c45a402384fe1a5200fc0071355005e0038c608013000400b80091d7e) (ReplayFast.packedGroup 3 0x1e0038550802b00140208008801f01d40074011a542003e0008abe800b003c28d8055000a00f49a9939109d61254008814f00a211c40308001029201ca008d391001e146c02a8009092a13ac00a80170b8e001c9cc8010801f003c00a8017800e0a1c9a94015804a0012007d1031b66002400380110202016494285f114f614d418e82c1002a055a002c055000e00140078e36800b001c861851b1b6601540038005003600046308e37009a11e424b80170032390c7f09023202a00ac11a811f27c2017c0214019800e146c71b804d002e125c23c805518c236cc002801b000201243039371052a115c3ca85f71c7a))) (q (ReplayFast.packedGroup 2 0x26ec00e8b14800b1bac001c015000600941bc80050046003a002c0150002000c1bf80188007005400480050006004400a800113762b641aa81190276287493e8e5c800700044dd8003000201a4171800b018e009a00ec36f0151006e58b879d15b1006603789bb0da22c5200bc18326a6010200ac06d002a) (q (ReplayFast.packedGroup 1 0x4002800300122c5c58a86a900262c12002c001002a0dfc9408003001226ec58b801305ce0d5400d4003800a00940018006800b000c00280010012) (ReplayFast.packedGroup 0 0x40068009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37270 : (runProg 6 (evenMask 217) (s37270,get4 s37270 0) p37270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h34 h36 h48 h58 h76 h82 h86 h88 h90 h98 h100 h102 h112 h116 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u58 (R u49 (R u34 Z2549 34) 49) 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R Z7518 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z5050 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5858 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2669 u50 50),Z6741,(R Z2669 u50 50),(R Z2669 u50 50)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z7708,(R u1 Z200 1)⟩,⟨(R u82 Z999 82),(R (R Z5218 u48 48) u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1959 102),Z6056,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6867,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z383,(R (R (R Z4747 u48 48) u76 76) u112 112),Z383,Z383⟩,⟨Z1236,(R Z5397 u86 86),Z1236,Z1236⟩,⟨(R u58 (R u34 Z2144 34) 58),(R Z6350 u88 88),(R u58 (R u34 Z2144 34) 58),(R u58 (R u34 Z2144 34) 58)⟩,⟨(R u127 Z3152 127),(R Z7065 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z587,(R (R Z4894 u48 48) u112 112),Z587,Z587⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5577 u48 48) u90 90) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2342,Z6596,Z2342,Z2342⟩,⟨(R u127 Z3297 127),Z7332,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7553 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R Z5086 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5955,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R Z6779 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z259,Z3858,(R Z7779 u116 116),Z259⟩,⟨(R Z1075 u81 81),Z5267,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2002,(R Z6092 u116 116),Z2002,Z2002⟩,⟨(R u58 Z2969 58),(R Z6918 u88 88),(R u58 Z2969 58),(R u58 Z2969 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4777,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u58 Z1298 58),(R Z5419 u90 90),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z6392 u88 88) u116 116),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3211,Z7096,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4923 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R (R Z5648 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2381,(R Z6643 u116 116),Z2381,Z2381⟩,⟨Z3380,(R Z7400 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R Z7585 u116 116),(R u1 Z91 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5123 u48 48) u112 112),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z5988,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R Z2801 u86 86),(R Z6802 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,Z3882,(R Z7846 u116 116),Z300⟩,⟨Z1167,(R Z5324 u86 86),Z1167,Z1167⟩,⟨(R u36 Z2037 36),Z6155,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3049 127),(R Z6955 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z475,(R Z4799 u90 90),Z475,Z475⟩,⟨Z1381,(R (R Z5484 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2237,Z6464,Z2237,Z2237⟩,⟨(R u63 Z3235 63),Z7123,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z697,(R (R Z4951 u76 76) u86 86),Z697,Z697⟩,⟨Z1507,(R (R Z5728 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6678 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7442,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3724,Z7665,(R u36 Z156 36)⟩,⟨(R Z964 u81 81),(R (R Z5187 u48 48) u112 112),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1885,(R Z6018 u116 116),Z1885,Z1885⟩,⟨Z2859,Z6832,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4500 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1191,(R Z5352 u86 86),Z1191,Z1191⟩,⟨Z2113,(R Z6282 u116 116),Z2113,Z2113⟩,⟨Z3107,Z6987,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4834 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,(R Z5520 u90 90),Z1403,Z1403⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6524 u116 116),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3258 127),Z7163,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R (R (R Z4987 u48 48) u76 76) u112 112),Z719,Z719⟩,⟨Z1536,(R (R Z5828 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R Z6717 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3514,(R (R Z7498 u88 88) u116 116),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R Z7533 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z5054 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R (R Z5864 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6745 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7716,(R u65 Z221 65)⟩,⟨Z1023,(R Z5228 u90 90),Z1023,Z1023⟩,⟨(R u102 Z1966 102),Z6068,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2912,(R Z6875 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z394,(R Z4752 u86 86),Z394,Z394⟩,⟨Z1273,(R Z5401 u86 86),Z1273,Z1273⟩,⟨(R u58 (R u34 Z2150 34) 58),(R Z6360 u88 88),(R u58 (R u34 Z2150 34) 58),(R u58 (R u34 Z2150 34) 58)⟩,⟨(R u127 Z3163 127),Z7077,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,Z4901,Z591,Z591⟩,⟨(R Z1445 u76 76),(R Z5585 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2347,Z6610,Z2347,Z2347⟩,⟨Z3318,Z7349,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R (R Z7558 u88 88) u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z5091,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,Z5966,Z1783,Z1783⟩,⟨Z2768,Z6786,Z2768,Z2768⟩⟩,⟨⟨(R Z270 u38 38),Z3863,(R Z7791 u116 116),(R Z270 u38 38)⟩,⟨Z1084,Z5296,Z1084,Z1084⟩,⟨Z2009,(R Z6115 u88 88),Z2009,Z2009⟩,⟨(R u58 Z2981 58),Z6930,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4783,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u58 Z1307 58),(R Z5430 u90 90),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2204,Z6404,Z2204,Z2204⟩,⟨Z3218,Z7107,Z3218,Z3218⟩⟩,⟨⟨Z671,(R (R (R Z4933 u48 48) u76 76) u112 112),Z671,Z671⟩,⟨Z1494,(R (R Z5659 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u102 Z2391 102),Z6654,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3395,(R Z7407 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R Z7624 u116 116),(R u65 Z115 65)⟩,⟨Z937,Z5136,Z937,Z937⟩,⟨(R u36 Z1827 36),Z5998,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2815 63),Z6809,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4036 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R Z5328 u86 86) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2060 102),Z6163,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3057 127),(R Z6968 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z483,Z4808,Z483,Z483⟩,⟨Z1390,Z5500,Z1390,Z1390⟩,⟨Z2242,Z6476,Z2242,Z2242⟩,⟨(R u63 Z3242 63),Z7138,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z705,(R (R (R Z4962 u48 48) u76 76) u112 112),Z705,Z705⟩,⟨Z1511,Z5737,Z1511,Z1511⟩,⟨(R u113 Z2525 113),Z6683,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R Z7471 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3745,Z7673,(R u36 Z161 36)⟩,⟨Z970,Z5192,Z970,Z970⟩,⟨(R (R Z1896 u33 33) u38 38),Z6023,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2875,(R Z6836 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z359,(R (R Z4680 u48 48) u112 112),Z359,Z359⟩,⟨Z1195,(R Z5361 u86 86),Z1195,Z1195⟩,⟨Z2121,Z6302,Z2121,Z2121⟩,⟨(R Z3120 u122 122),Z7005,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4851,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1407,(R Z5529 u90 90),Z1407,Z1407⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6575,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3263 127),Z7168,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,(R Z5005 u76 76),Z723,Z723⟩,⟨(R Z1549 u90 90),Z5835,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2632 113),Z6724,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7504 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7537 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z5066,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1645,(R (R Z5870 u48 48) u112 112),Z1645,Z1645⟩,⟨(R u113 Z2731 113),Z6766,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7724 u116 116),(R u65 Z232 65)⟩,⟨Z1046,(R Z5234 u90 90),Z1046,Z1046⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6076,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u49 Z2932 49),(R Z6881 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4761,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5411 u86 86),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u58 Z2155 58),(R Z6378 u88 88),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3175,(R Z7086 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4905 u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1465,Z5605,Z1465,Z1465⟩,⟨Z2358,(R Z6619 u116 116),Z2358,Z2358⟩,⟨Z3323,(R Z7374 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3632,(R (R Z7564 u88 88) u116 116),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5102 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1811,(R Z5973 u88 88),Z1811,Z1811⟩,⟨(R (R Z2779 u38 38) u50 50),(R Z6793 u88 88),(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩⟩,⟨⟨Z275,Z3869,(R Z7812 u116 116),Z275⟩,⟨Z1091,Z5310,Z1091,Z1091⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R u58 (R Z2990 u50 50) 58),Z6937,(R u58 (R Z2990 u50 50) 58),(R u58 (R Z2990 u50 50) 58)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4787 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5441,Z1362,Z1362⟩,⟨Z2218,Z6423,Z2218,Z2218⟩,⟨(R Z3225 u122 122),Z7112,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z686,(R (R Z4937 u76 76) u86 86),Z686,Z686⟩,⟨Z1499,(R (R Z5683 u48 48) u112 112),Z1499,Z1499⟩,⟨(R Z2397 u112 112),Z6660,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3418,Z7423,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7639,(R u65 Z126 65)⟩,⟨Z943,Z5146,Z943,Z943⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6004,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u127 Z2840 127),Z6818,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4297 u48 48) u86 86) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1183,(R (R Z5337 u86 86) u90 90),Z1183,Z1183⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨Z3068,Z6975,Z3068,Z3068⟩⟩,⟨⟨Z503,Z4812,Z503,Z503⟩,⟨Z1395,(R (R Z5505 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u36 Z2250 36),Z6486,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3250 127),Z7152,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R (R Z4968 u76 76) u90 90),Z710,Z710⟩,⟨Z1515,(R (R Z5748 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2530 113),(R Z6692 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z7486 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3765,(R Z7682 u116 116),(R Z188 u76 76)⟩,⟨Z980,(R Z5197 u86 86),Z980,Z980⟩,⟨(R u102 Z1901 102),Z6038,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2881,Z6852,Z2881,Z2881⟩⟩,⟨⟨Z370,(R Z4733 u76 76),Z370,Z370⟩,⟨Z1199,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1199,Z1199⟩,⟨Z2131,Z6323,Z2131,Z2131⟩,⟨(R u63 Z3126 63),(R Z7019 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4857,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R Z5539 u90 90),Z1411,Z1411⟩,⟨Z2302,Z6582,Z2302,Z2302⟩,⟨(R u63 Z3268 63),(R Z7308 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5011 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1553,Z5846,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6729,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R Z7508 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7547 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z5077 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,Z5935,Z1655,Z1655⟩,⟨(R u113 Z2739 113),Z6773,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7730 u116 116),(R u65 Z239 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5261,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1978,Z6087,Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z6894,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R Z4768 u86 86),Z406,Z406⟩,⟨Z1291,(R Z5415 u86 86),Z1291,Z1291⟩,⟨Z2169,(R Z6387 u88 88),Z2169,Z2169⟩,⟨(R u58 Z3194 58),(R Z7091 u88 88),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R (R Z5634 u48 48) u112 112),Z1478,Z1478⟩,⟨(R Z2373 u38 38),Z6631,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3359,(R Z7389 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7576,(R u65 Z66 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R Z5111 u48 48) u90 90) u112 112),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1815 u100 100),Z5978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2790,(R Z6798 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z286 102),Z3878,(R Z7830 u116 116),(R u102 Z286 102)⟩,⟨Z1130,(R Z5315 u86 86),Z1130,Z1130⟩,⟨Z2028,Z6144,Z2028,Z2028⟩,⟨(R u63 Z3035 63),(R Z6948 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z465,(R (R (R Z4795 u48 48) u86 86) u112 112),Z465,Z465⟩,⟨Z1370,(R (R Z5460 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2225,Z6450,Z2225,Z2225⟩,⟨(R Z3229 u122 122),Z7116,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z691,(R (R Z4945 u76 76) u86 86),Z691,Z691⟩,⟨Z1503,(R (R Z5698 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6668,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,Z7432,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,Z7655,(R u65 Z130 65)⟩,⟨Z951,Z5175,Z951,Z951⟩,⟨(R u36 Z1837 36),Z6012,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2849 127),(R Z6826 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4389 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1187,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1187,Z1187⟩,⟨(R Z2107 u33 33),Z6250,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u58 Z3086 58),Z6980,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4822 u48 48) u90 90) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1399,(R Z5514 u90 90),Z1399,Z1399⟩,⟨(R u36 Z2257 36),Z6515,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3254 127),Z7156,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,(R (R Z4976 u76 76) u90 90),Z715,Z715⟩,⟨Z1519,Z5752,Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R Z6704 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3503,(R Z7494 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3774,Z7700,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z991 u18 18),(R Z5206 u86 86),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u102 Z1952 102),(R Z6046 u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2885,(R Z6860 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z377,(R (R Z4737 u76 76) u90 90),Z377,Z377⟩,⟨Z1203,(R Z5392 u86 86),Z1203,Z1203⟩,⟨Z2136,(R Z6338 u116 116),Z2136,Z2136⟩,⟨(R u63 Z3139 63),(R Z7031 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z580,Z4886,Z580,Z580⟩,⟨Z1425,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1425,Z1425⟩,⟨Z2318,(R Z6590 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3291 127),(R Z7314 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5040 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5850,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2664 36),Z6735,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3546,(R Z7514 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z7519 u88 88) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R (R Z5859 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2700,Z6742,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3816,(R Z7709 u116 116),(R u1 Z201 1)⟩,⟨Z1004,Z5219,Z1004,Z1004⟩,⟨(R u102 Z1960 102),Z6058,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2909 u88 88),Z6870,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z386,(R Z4748 u76 76),Z386,Z386⟩,⟨Z1238,(R Z5398 u86 86),Z1238,Z1238⟩,⟨(R u34 Z2145 34),(R Z6354 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3153 127),(R Z7068 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z588,(R (R Z4898 u48 48) u112 112),Z588,Z588⟩,⟨(R Z1442 u90 90),(R (R (R Z5581 u48 48) u90 90) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2343,Z6603,Z2343,Z2343⟩,⟨(R u127 Z3299 127),Z7338,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3614,(R (R Z7554 u88 88) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z763 15),(R Z5087 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6781,Z2755,Z2755⟩⟩,⟨⟨Z261,Z3860,Z7787,Z261⟩,⟨Z1078,(R (R Z5288 u48 48) u112 112),Z1078,Z1078⟩,⟨Z2004,Z6095,Z2004,Z2004⟩,⟨(R u58 Z2972 58),Z6921,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4780 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1300,(R Z5420 u90 90),Z1300,Z1300⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z6394 u88 88),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3212,Z7102,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),(R Z4924 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,(R (R Z5649 u48 48) u112 112),Z1483,Z1483⟩,⟨(R u102 Z2382 102),(R Z6644 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3392,(R Z7402 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,Z7586,(R u1 Z100 1)⟩,⟨Z917,Z5125,Z917,Z917⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5994,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2806,(R (R Z6803 u88 88) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1168,(R Z5325 u86 86),Z1168,Z1168⟩,⟨Z2040,Z6156,Z2040,Z2040⟩,⟨(R u127 Z3050 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,Z4800,Z478,Z478⟩,⟨Z1382,(R (R Z5490 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2238,Z6466,Z2238,Z2238⟩,⟨(R u63 Z3238 63),Z7124,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R (R Z4952 u76 76) u90 90),Z702,Z702⟩,⟨Z1508,(R (R Z5734 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R Z6679 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z7454,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3737,Z7668,Z158⟩,⟨(R Z966 u81 81),(R (R Z5188 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6019 u116 116),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2871,Z6833,Z2871,Z2871⟩⟩,⟨⟨Z349,(R (R Z4540 u48 48) u112 112),Z349,Z349⟩,⟨Z1192,(R Z5356 u86 86),Z1192,Z1192⟩,⟨Z2115,(R Z6284 u116 116),Z2115,Z2115⟩,⟨Z3116,(R Z6989 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z519 15),Z4835,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R Z5521 u90 90),Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6526,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7164 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,(R Z4988 u76 76),Z720,Z720⟩,⟨Z1542,(R (R Z5832 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2598 49),Z6719,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3515,(R Z7499 u88 88),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7534 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z5057 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1630,(R (R Z5865 u48 48) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2717 49),Z6746,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,Z7719,(R u65 Z225 65)⟩,⟨Z1025,(R Z5230 u90 90),Z1025,Z1025⟩,⟨(R u102 Z1970 102),Z6071,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6876,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z397,Z4753,Z397,Z397⟩,⟨Z1274,(R Z5402 u86 86),Z1274,Z1274⟩,⟨(R u58 Z2152 58),(R Z6372 u88 88),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u127 Z3164 127),(R Z7079 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4902,Z618,Z618⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5594 u48 48) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2348,Z6611,Z2348,Z2348⟩,⟨Z3319,(R Z7350 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3618,(R Z7559 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z787 79),Z5095,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1791 u33 33),Z5968,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2774 u38 38) u50 50),Z6788,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩⟩,⟨⟨(R Z271 u38 38),Z3864,(R Z7794 u116 116),(R Z271 u38 38)⟩,⟨Z1085,(R (R Z5307 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2010,(R Z6116 u88 88),Z2010,Z2010⟩,⟨(R u58 Z2984 58),(R Z6932 u88 88),(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4784 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1309 u18 18),Z5432,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2212,Z6414,Z2212,Z2212⟩,⟨Z3219,Z7109,Z3219,Z3219⟩⟩,⟨⟨Z676,(R Z4934 u76 76),Z676,Z676⟩,⟨Z1495,Z5660,Z1495,Z1495⟩,⟨(R u102 Z2392 102),Z6655,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3397,(R (R Z7408 u88 88) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R Z7630 u116 116),(R u65 Z116 65)⟩,⟨Z939,Z5141,Z939,Z939⟩,⟨(R u36 Z1828 36),Z5999,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2826 63),Z6812,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4173 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R Z5329 u86 86) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2066,Z6164,Z2066,Z2066⟩,⟨(R u127 Z3061 127),Z6969,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,(R (R Z4809 u48 48) u112 112),Z484,Z484⟩,⟨Z1392,Z5502,Z1392,Z1392⟩,⟨(R u36 Z2244 36),Z6478,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3247 63),Z7141,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z707,(R Z4963 u76 76),Z707,Z707⟩,⟨Z1512,(R (R Z5739 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2526 113),Z6684,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z7472,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3746,Z7678,Z162⟩,⟨Z975,(R Z5193 u86 86),Z975,Z975⟩,⟨(R Z1897 u33 33),Z6024,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2877,Z6837,Z2877,Z2877⟩⟩,⟨⟨Z365,(R (R Z4712 u48 48) u112 112),Z365,Z365⟩,⟨Z1196,(R Z5362 u86 86),Z1196,Z1196⟩,⟨Z2122,Z6304,Z2122,Z2122⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7006 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4852,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1408,(R Z5531 u90 90),Z1408,Z1408⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6576,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3264,(R Z7170 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1550 u86 86),Z5838,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2633 113),Z6726,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7505 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7541 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z5070,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1648,(R (R Z5871 u48 48) u112 112),Z1648,Z1648⟩,⟨(R u113 Z2732 113),Z6767,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7725,(R u65 Z233 65)⟩,⟨Z1048,Z5236,Z1048,Z1048⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6079,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u113 Z2952 113),(R Z6887 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4764 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u58 (R u34 Z2156 34) 58),(R Z6380 u88 88),(R u58 (R u34 Z2156 34) 58),(R u58 (R u34 Z2156 34) 58)⟩,⟨Z3177,(R Z7088 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4907 u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,Z5606,Z1468,Z1468⟩,⟨Z2367,(R Z6620 u116 116),Z2367,Z2367⟩,⟨Z3324,(R Z7380 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7567,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5103 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5974 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2781,(R Z6794 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z277 102),Z3873,(R Z7815 u116 116),(R u102 Z277 102)⟩,⟨Z1092,Z5311,Z1092,Z1092⟩,⟨Z2024,Z6139,Z2024,Z2024⟩,⟨(R u58 (R Z2991 u50 50) 58),(R Z6943 u116 116),(R u58 (R Z2991 u50 50) 58),(R u58 (R Z2991 u50 50) 58)⟩⟩,⟨⟨Z455,(R Z4788 u86 86),Z455,Z455⟩,⟨Z1364,Z5443,Z1364,Z1364⟩,⟨Z2219,Z6430,Z2219,Z2219⟩,⟨(R Z3226 u122 122),Z7113,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z688,(R (R (R Z4938 u76 76) u86 86) u90 90),Z688,Z688⟩,⟨Z1500,(R (R Z5689 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2401,(R Z6663 u116 116),Z2401,Z2401⟩,⟨Z3420,Z7425,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7640 u116 116),(R u65 Z127 65)⟩,⟨Z948,Z5147,Z948,Z948⟩,⟨(R u36 (R u34 Z1832 34) 36),Z6007,(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨(R u127 Z2841 127),Z6820,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1184,(R (R Z5339 u86 86) u90 90),Z1184,Z1184⟩,⟨Z2084,Z6244,Z2084,Z2084⟩,⟨Z3071,Z6977,Z3071,Z3071⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4813 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1396,Z5506,Z1396,Z1396⟩,⟨(R u36 Z2251 36),Z6488,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3251 127),Z7153,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,(R (R Z4972 u76 76) u90 90),Z711,Z711⟩,⟨Z1516,(R (R Z5749 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6695,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z7489 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3769,Z7683,(R (R Z189 u76 76) u100 100)⟩,⟨Z987,(R Z5201 u86 86),Z987,Z987⟩,⟨(R u102 Z1905 102),Z6039,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2882,(R Z6853 u116 116),Z2882,Z2882⟩⟩,⟨⟨Z372,(R Z4734 u76 76),Z372,Z372⟩,⟨Z1200,(R Z5370 u86 86),Z1200,Z1200⟩,⟨Z2133,Z6328,Z2133,Z2133⟩,⟨(R u63 Z3127 63),Z7020,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,Z4858,Z567,Z567⟩,⟨Z1412,(R Z5540 u90 90),Z1412,Z1412⟩,⟨Z2303,Z6584,Z2303,Z2303⟩,⟨(R u63 Z3269 63),(R Z7309 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5847 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),Z6732,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3539,(R (R Z7509 u88 88) u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7548 u88 88),(R u65 Z25 65)⟩,⟨Z758,(R Z5081 u86 86),Z758,Z758⟩,⟨(R Z1656 u88 88),(R Z5942 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2743 113),Z6774,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3848,Z7772,Z244⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5264 u48 48) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1989,Z6088,Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6896,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4769,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u58 Z1292 58),(R Z5416 u86 86),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2175,(R (R Z6389 u88 88) u116 116),Z2175,Z2175⟩,⟨(R u58 Z3195 58),(R (R Z7092 u88 88) u116 116),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4918 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,Z5636,Z1479,Z1479⟩,⟨(R (R Z2374 u38 38) u48 48),Z6635,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3372,(R Z7395 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3641,Z7581,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5112 u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1817,Z5980,Z1817,Z1817⟩,⟨(R u102 Z2791 102),(R Z6799 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3879,Z7833,(R u102 Z288 102)⟩,⟨Z1153,(R Z5316 u86 86),Z1153,Z1153⟩,⟨Z2029,Z6147,Z2029,Z2029⟩,⟨(R u63 Z3036 63),(R Z6950 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z471,(R Z4796 u86 86),Z471,Z471⟩,⟨Z1371,Z5461,Z1371,Z1371⟩,⟨Z2229,Z6452,Z2229,Z2229⟩,⟨(R u63 Z3232 63),Z7119,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z692,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z692,Z692⟩,⟨Z1504,(R (R Z5702 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6674,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,Z7436,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7657 u116 116),Z139⟩,⟨Z952,Z5177,Z952,Z952⟩,⟨(R u36 Z1838 36),Z6014,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2850 127),Z6827,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4397 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1188,(R Z5349 u86 86),Z1188,Z1188⟩,⟨(R Z2108 u33 33),Z6260,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u58 Z3087 58),Z6983,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4823 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1400,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1400,Z1400⟩,⟨Z2258,Z6520,Z2258,Z2258⟩,⟨(R u127 Z3255 127),Z7158,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R (R Z4977 u76 76) u90 90),Z716,Z716⟩,⟨Z1520,(R (R Z5819 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6713,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3505,(R Z7495 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3794,Z7701,Z194⟩,⟨(R Z993 u18 18),(R Z5207 u86 86),(R Z993 u18 18),(R Z993 u18 18)⟩,⟨(R u102 Z1953 102),(R Z6047 u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2888,Z6861,Z2888,Z2888⟩⟩,⟨⟨Z378,(R Z4738 u76 76),Z378,Z378⟩,⟨Z1205,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1205,Z1205⟩,⟨(R u34 Z2141 34),(R Z6339 u116 116),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3140 63),(R Z7034 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z581,Z4887,Z581,Z581⟩,⟨Z1427,(R Z5569 u90 90),Z1427,Z1427⟩,⟨Z2319,(R Z6591 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3292 127),(R Z7315 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5041 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5851,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,Z6736,Z2665,Z2665⟩,⟨Z3547,(R Z7515 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7520 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1617,Z5860,Z1617,Z1617⟩,⟨(R u49 Z2701 49),Z6743,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,Z7714,(R u1 Z206 1)⟩,⟨(R u82 Z1010 82),(R Z5222 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1964 102),Z6059,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6871 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z390,(R Z4749 u76 76),Z390,Z390⟩,⟨Z1259,(R (R (R Z5399 u48 48) u86 86) u112 112),Z1259,Z1259⟩,⟨(R u58 Z2146 58),(R Z6356 u88 88),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u127 Z3154 127),Z7070,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z589,(R (R Z4899 u48 48) u112 112),Z589,Z589⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5582 u48 48) u90 90) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2344,Z6607,Z2344,Z2344⟩,⟨(R Z3316 u112 112),(R Z7340 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7555 u88 88),Z35⟩,⟨(R u15 Z764 15),(R Z5088 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u50 50),Z5958,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u50 50)⟩,⟨Z2757,Z6782,Z2757,Z2757⟩⟩,⟨⟨Z268,Z3861,(R Z7788 u116 116),Z268⟩,⟨Z1079,(R (R Z5294 u48 48) u112 112),Z1079,Z1079⟩,⟨Z2006,Z6096,Z2006,Z2006⟩,⟨(R u58 Z2977 58),Z6925,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4781,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u58 Z1301 58),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2189,(R Z6395 u88 88),Z2189,Z2189⟩,⟨Z3213,Z7103,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R Z4926 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,Z5650,Z1491,Z1491⟩,⟨(R u102 Z2383 102),Z6647,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3393,(R Z7403 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R Z7602 u116 116),(R u1 Z101 1)⟩,⟨Z935,(R (R Z5134 u48 48) u112 112),Z935,Z935⟩,⟨(R u36 Z1824 36),Z5995,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2808 63),(R Z6804 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1171,(R Z5326 u86 86),Z1171,Z1171⟩,⟨(R u36 Z2049 36),(R Z6159 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3051 127),(R Z6957 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,Z4802,Z481,Z481⟩,⟨Z1388,Z5491,Z1388,Z1388⟩,⟨Z2240,Z6472,Z2240,Z2240⟩,⟨(R u63 Z3239 63),(R Z7125 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z703,(R Z4953 u76 76),Z703,Z703⟩,⟨Z1509,Z5735,Z1509,Z1509⟩,⟨(R u49 Z2518 49),(R Z6680 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R Z7458 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3741,(R Z7670 u116 116),(R u36 Z159 36)⟩,⟨(R Z967 u81 81),(R (R Z5189 u48 48) u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6020 u116 116),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2872,Z6834,Z2872,Z2872⟩⟩,⟨⟨Z353,(R (R Z4657 u48 48) u112 112),Z353,Z353⟩,⟨Z1193,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1193,Z1193⟩,⟨Z2116,Z6286,Z2116,Z2116⟩,⟨(R (R Z3118 u116 116) u122 122),Z6990,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4836,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,(R Z5525 u90 90),Z1405,Z1405⟩,⟨(R (R Z2291 u76 76) u112 112),Z6527,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3260 127),Z7165,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,(R Z4989 u76 76),Z721,Z721⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5833 u48 48) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2607 49),Z6720,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R Z7501 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R Z7535 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z5059 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1631,Z5867,Z1631,Z1631⟩,⟨(R u49 Z2719 49),Z6764,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R Z7720 u116 116),(R u65 Z226 65)⟩,⟨Z1031,(R (R (R Z5231 u48 48) u90 90) u112 112),Z1031,Z1031⟩,⟨(R u102 (R Z1971 u98 98) 102),Z6072,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6878 u116 116),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4754 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1280,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1280,Z1280⟩,⟨(R u58 (R u34 Z2153 34) 58),(R Z6375 u88 88),(R u58 (R u34 Z2153 34) 58),(R u58 (R u34 Z2153 34) 58)⟩,⟨(R u127 Z3165 127),(R Z7083 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4903,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨Z2354,Z6612,Z2354,Z2354⟩,⟨Z3320,Z7351,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R Z7561 u88 88) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R (R Z5098 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R (R Z2776 u38 38) u50 50),(R Z6790 u116 116),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩⟩,⟨⟨(R Z272 u38 38),Z3866,(R Z7805 u116 116),(R Z272 u38 38)⟩,⟨Z1086,(R (R Z5308 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2013,Z6122,Z2013,Z2013⟩,⟨(R u58 (R Z2986 u50 50) 58),Z6934,(R u58 (R Z2986 u50 50) 58),(R u58 (R Z2986 u50 50) 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4785 u86 86) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5439 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2214,Z6416,Z2214,Z2214⟩,⟨Z3223,Z7110,Z3223,Z3223⟩⟩,⟨⟨Z678,(R Z4935 u76 76),Z678,Z678⟩,⟨Z1496,Z5661,Z1496,Z1496⟩,⟨Z2393,Z6656,Z2393,Z2393⟩,⟨Z3399,(R Z7409 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,Z7636,(R u65 Z117 65)⟩,⟨Z940,(R (R Z5144 u48 48) u112 112),Z940,Z940⟩,⟨(R u36 (R u34 Z1829 34) 36),Z6000,(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R u127 Z2834 127),(R Z6815 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4176 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R (R Z5333 u86 86) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2072 102),Z6234,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3062 127),Z6971,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z485,Z4810,Z485,Z485⟩,⟨Z1393,(R (R Z5503 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2245,(R Z6482 u116 116),Z2245,Z2245⟩,⟨(R u127 Z3248 127),(R Z7142 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,(R Z4964 u76 76),Z708,Z708⟩,⟨Z1513,(R (R Z5743 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z6690 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7480 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z173,Z3756,(R Z7679 u116 116),Z173⟩,⟨Z976,(R (R Z5194 u86 86) u90 90),Z976,Z976⟩,⟨(R u102 Z1899 102),Z6030,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2878,Z6849,Z2878,Z2878⟩⟩,⟨⟨Z366,(R (R Z4716 u48 48) u112 112),Z366,Z366⟩,⟨Z1197,(R Z5365 u86 86),Z1197,Z1197⟩,⟨Z2125,Z6308,Z2125,Z2125⟩,⟨(R Z3122 u116 116),Z7007,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4855 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1409,(R Z5535 u90 90),Z1409,Z1409⟩,⟨Z2295,Z6579,Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R Z7304 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5009 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5839 u48 48) u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z6727,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R Z7506 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7543 u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z5073 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5872,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2733 113),Z6768,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7727 u116 116),(R u65 Z237 65)⟩,⟨Z1063,Z5245,Z1063,Z1063⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6082,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u113 Z2953 113),Z6889,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4765,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5413 u48 48) u86 86) u112 112),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2163,(R Z6384 u88 88),Z2163,Z2163⟩,⟨(R u58 Z3182 58),(R Z7089 u88 88),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4908 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,Z5607,Z1470,Z1470⟩,⟨(R (R Z2369 u38 38) u48 48),Z6623,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3326,Z7381,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7571,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5104 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5975 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2782 102),(R Z6795 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R Z7824 u116 116),(R u102 Z282 102)⟩,⟨Z1096,(R (R Z5313 u86 86) u90 90),Z1096,Z1096⟩,⟨Z2025,Z6140,Z2025,Z2025⟩,⟨(R u63 Z3024 63),Z6944,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4791 u86 86),Z459,Z459⟩,⟨Z1366,(R (R Z5450 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2223,(R Z6438 u116 116),Z2223,Z2223⟩,⟨Z3227,Z7114,Z3227,Z3227⟩⟩,⟨⟨Z689,(R (R Z4939 u76 76) u86 86),Z689,Z689⟩,⟨Z1501,Z5692,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6664 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,Z7429,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7641,(R u65 Z128 65)⟩,⟨Z949,(R (R Z5168 u48 48) u112 112),Z949,Z949⟩,⟨(R u36 (R u34 Z1833 34) 36),Z6008,(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨(R u127 Z2846 127),Z6822,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4309 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1185,(R Z5341 u86 86),Z1185,Z1185⟩,⟨Z2096,Z6246,Z2096,Z2096⟩,⟨(R u58 Z3073 58),Z6978,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4815 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1397,Z5507,Z1397,Z1397⟩,⟨Z2252,Z6507,Z2252,Z2252⟩,⟨(R u127 Z3252 127),Z7154,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,(R (R Z4974 u76 76) u90 90),Z713,Z713⟩,⟨Z1517,Z5750,Z1517,Z1517⟩,⟨(R u113 Z2532 113),Z6696,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z7490 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3771,(R Z7685 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨Z988,(R (R (R Z5204 u48 48) u86 86) u112 112),Z988,Z988⟩,⟨(R u102 Z1906 102),Z6042,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2883,Z6854,Z2883,Z2883⟩⟩,⟨⟨Z375,(R (R Z4735 u76 76) u86 86),Z375,Z375⟩,⟨Z1201,(R Z5371 u86 86),Z1201,Z1201⟩,⟨Z2134,Z6330,Z2134,Z2134⟩,⟨(R u63 Z3128 63),(R Z7028 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,(R (R Z4879 u48 48) u112 112),Z576,Z576⟩,⟨Z1413,(R Z5541 u90 90),Z1413,Z1413⟩,⟨Z2312,Z6587,Z2312,Z2312⟩,⟨(R u63 Z3271 63),(R Z7311 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5037 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5848 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,Z6733,Z2652,Z2652⟩,⟨Z3542,(R Z7510 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7549 u88 88) u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),(R Z5943 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6776 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3849,(R Z7773 u116 116),Z247⟩,⟨(R (R Z1072 u81 81) u86 86),Z5265,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1990,(R Z6090 u116 116),Z1990,Z1990⟩,⟨(R Z2961 u122 122),(R Z6898 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4770 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1294,(R Z5417 u86 86),Z1294,Z1294⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z6390 u88 88) u116 116),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u58 Z3196 58),(R Z7093 u88 88),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4919 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,(R (R Z5643 u48 48) u112 112),Z1480,Z1480⟩,⟨(R u102 Z2379 102),Z6638,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3375,(R Z7398 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3642,Z7583,(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5114 u90 90),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z5985,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u102 Z2793 102),(R Z6800 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3880,(R Z7837 u116 116),(R u102 Z291 102)⟩,⟨Z1154,(R Z5320 u86 86),Z1154,Z1154⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨(R u63 Z3037 63),(R Z6952 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R Z4797 u86 86),Z472,Z472⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨Z2230,Z6458,Z2230,Z2230⟩,⟨(R u63 Z3233 63),Z7120,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,(R (R Z4949 u76 76) u86 86),Z694,Z694⟩,⟨Z1505,(R (R Z5703 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6675,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3439,Z7437,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7662,Z141⟩,⟨Z960,(R (R Z5179 u48 48) u112 112),Z960,Z960⟩,⟨(R u36 Z1843 36),Z6015,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u127 Z2852 127),Z6830,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4405 u48 48) u90 90) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1189,(R Z5350 u86 86),Z1189,Z1189⟩,⟨Z2110,Z6276,Z2110,Z2110⟩,⟨Z3091,Z6984,Z3091,Z3091⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4825 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1401,(R Z5518 u90 90),Z1401,Z1401⟩,⟨(R u36 Z2262 36),(R Z6521 u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3256 127),Z7159,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,(R (R Z4978 u76 76) u90 90),Z717,Z717⟩,⟨Z1529,Z5822,Z1529,Z1529⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6715,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3508,(R Z7496 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,(R Z7702 u116 116),(R u1 Z195 1)⟩,⟨(R Z996 u18 18),Z5211,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u102 Z1954 102),Z6051,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2899,Z6864,Z2899,Z2899⟩⟩,⟨⟨Z379,(R Z4740 u76 76),Z379,Z379⟩,⟨Z1208,(R Z5395 u86 86),Z1208,Z1208⟩,⟨(R u58 Z2142 58),(R Z6340 u116 116),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3149,(R Z7054 u88 88),Z3149,Z3149⟩⟩,⟨⟨Z585,Z4888,Z585,Z585⟩,⟨Z1429,(R Z5571 u90 90),Z1429,Z1429⟩,⟨Z2326,(R Z6592 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3294 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5853 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2666 36),Z6737,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3551,(R Z7516 u88 88),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R Z7532 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1627,(R (R Z5863 u48 48) u112 112),Z1627,Z1627⟩,⟨(R u49 Z2706 49),Z6744,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7715 u116 116),(R u1 Z213 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5224 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1965 102),Z6067,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6872,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨Z1260,(R Z5400 u86 86),Z1260,Z1260⟩,⟨(R u58 Z2148 58),(R Z6358 u88 88),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u127 Z3162 127),Z7071,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R (R Z4900 u48 48) u112 112),Z590,Z590⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5583 u48 48) u90 90) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2345,Z6608,Z2345,Z2345⟩,⟨Z3317,Z7346,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7557 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z5090,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1770 36),Z5960,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2762,Z6784,Z2762,Z2762⟩⟩,⟨⟨(R Z269 u38 38),Z3862,Z7789,(R Z269 u38 38)⟩,⟨Z1080,Z5295,Z1080,Z1080⟩,⟨Z2007,Z6106,Z2007,Z2007⟩,⟨(R u58 Z2978 58),(R Z6929 u116 116),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4782,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u58 Z1304 58),(R Z5428 u90 90),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2203,Z6402,Z2203,Z2203⟩,⟨Z3217,(R Z7104 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z669,(R Z4930 u76 76),Z669,Z669⟩,⟨Z1492,Z5656,Z1492,Z1492⟩,⟨Z2384,Z6648,Z2384,Z2384⟩,⟨Z3394,(R Z7406 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,Z7616,(R u1 Z104 1)⟩,⟨Z936,Z5135,Z936,Z936⟩,⟨(R u36 Z1826 36),Z5996,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2814 63),Z6807,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3985 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1174,(R (R Z5327 u86 86) u90 90),Z1174,Z1174⟩,⟨(R u102 Z2059 102),(R Z6160 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3056 127),Z6959,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z482,Z4806,Z482,Z482⟩,⟨Z1389,(R (R Z5495 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨(R u63 Z3241 63),Z7126,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4955 u76 76),Z704,Z704⟩,⟨Z1510,Z5736,Z1510,Z1510⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),Z6682,(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,⟨Z3456,(R Z7465 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3742,Z7671,(R u36 Z160 36)⟩,⟨(R Z969 u81 81),Z5191,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6022,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2874,Z6835,Z2874,Z2874⟩⟩,⟨⟨Z356,(R (R Z4660 u48 48) u112 112),Z356,Z356⟩,⟨Z1194,(R Z5360 u86 86),Z1194,Z1194⟩,⟨Z2119,(R Z6294 u88 88),Z2119,Z2119⟩,⟨(R (R Z3119 u116 116) u122 122),Z7002,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4845 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1406,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1406,Z1406⟩,⟨(R (R Z2292 u76 76) u100 100),Z6528,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3261 127),(R Z7167 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,(R (R (R Z4998 u48 48) u76 76) u112 112),Z722,Z722⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5834 u48 48) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6722,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R Z7503 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3575,(R (R Z7536 u88 88) u116 116),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z751 79),Z5062,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1644,(R (R Z5869 u48 48) u112 112),Z1644,Z1644⟩,⟨(R u113 Z2727 113),(R Z6765 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7723,(R u65 Z227 65)⟩,⟨Z1044,(R Z5232 u90 90),Z1044,Z1044⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6075,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u49 Z2930 49),Z6879,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z401,Z4757,Z401,Z401⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 Z2154 34),(R Z6376 u88 88),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3166 127),(R Z7084 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4904 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5604 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2355,Z6615,Z2355,Z2355⟩,⟨Z3321,Z7363,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3620,(R Z7562 u88 88),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z810 u76 76) u112 112),Z5099,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1809,Z5972,Z1809,Z1809⟩,⟨(R (R Z2778 u38 38) u50 50),Z6791,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨(R Z273 u38 38),Z3868,(R Z7809 u116 116),(R Z273 u38 38)⟩,⟨Z1090,(R (R Z5309 u48 48) u112 112),Z1090,Z1090⟩,⟨Z2015,Z6135,Z2015,Z2015⟩,⟨(R u58 (R Z2989 u50 50) 58),Z6935,(R u58 (R Z2989 u50 50) 58),(R u58 (R Z2989 u50 50) 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4786 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5440,Z1343,Z1343⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R Z3224 u122 122),Z7111,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z682,(R Z4936 u76 76),Z682,Z682⟩,⟨Z1497,Z5662,Z1497,Z1497⟩,⟨(R u102 Z2394 102),Z6659,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3417,Z7412,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,Z7638,(R u65 Z118 65)⟩,⟨Z941,Z5145,Z941,Z941⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6003,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u127 Z2837 127),Z6816,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4241,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6238 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3063 127),Z6973,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z492,Z4811,Z492,Z492⟩,⟨Z1394,(R (R Z5504 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2246,(R Z6484 u116 116),Z2246,Z2246⟩,⟨(R u127 Z3249 127),(R Z7149 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,(R (R Z4966 u76 76) u90 90),Z709,Z709⟩,⟨Z1514,(R (R Z5747 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2528 113),(R Z6691 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z7481,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z179,Z3763,Z7680,Z179⟩,⟨Z977,(R Z5196 u86 86),Z977,Z977⟩,⟨(R u102 Z1900 102),Z6031,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2880,Z6851,Z2880,Z2880⟩⟩,⟨⟨Z369,(R (R Z4720 u48 48) u112 112),Z369,Z369⟩,⟨Z1198,(R Z5366 u86 86),Z1198,Z1198⟩,⟨Z2130,Z6316,Z2130,Z2130⟩,⟨(R (R Z3123 u116 116) u122 122),Z7018,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4856,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1410,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1410,Z1410⟩,⟨Z2300,Z6580,Z2300,Z2300⟩,⟨(R u63 Z3266 63),(R Z7307 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5010 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5843 u48 48) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),(R Z6728 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7507 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7546 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R (R Z5074 u86 86) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),Z5874,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2738 113),Z6771,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,Z7728,(R u65 Z238 65)⟩,⟨Z1064,(R (R Z5254 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1977,Z6083,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6890,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4767,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1287 u81 81),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2166,(R Z6386 u88 88),Z2166,Z2166⟩,⟨(R u58 Z3188 58),(R Z7090 u88 88),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4910 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5628 u48 48) u112 112),Z1471,Z1471⟩,⟨(R (R Z2370 u38 38) u48 48),Z6624,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3327,(R Z7385 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3637,(R Z7575 u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z906 82),(R Z5108 u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1814 u100 100),(R Z5976 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2787 102),(R Z6797 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z284,Z3875,Z7825,Z284⟩,⟨Z1129,(R Z5314 u86 86),Z1129,Z1129⟩,⟨Z2027,Z6143,Z2027,Z2027⟩,⟨(R u63 Z3025 63),(R Z6947 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z462,(R Z4792 u86 86),Z462,Z462⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2224,(R Z6440 u116 116),Z2224,Z2224⟩,⟨(R Z3228 u122 122),(R Z7115 u116 116),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z690,(R (R Z4941 u76 76) u86 86),Z690,Z690⟩,⟨Z1502,(R (R Z5694 u48 48) u112 112),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6667,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R Z7431 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z7653,(R u65 Z129 65)⟩,⟨Z950,(R (R Z5174 u48 48) u112 112),Z950,Z950⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6010,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u127 Z2847 127),Z6824,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4356 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1186,(R Z5345 u86 86),Z1186,Z1186⟩,⟨(R Z2104 u33 33),Z6248,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u58 Z3085 58),(R Z6979 u116 116),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4819 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1398,(R Z5510 u90 90),Z1398,Z1398⟩,⟨(R u36 Z2256 36),Z6514,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3253 127),(R Z7155 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z714,Z714⟩,⟨Z1518,Z5751,Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z6703 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R Z7492 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3773,Z7698,(R (R Z192 u76 76) u100 100)⟩,⟨Z989,(R Z5205 u86 86),Z989,Z989⟩,⟨Z1923,Z6043,Z1923,Z1923⟩,⟨Z2884,Z6858,Z2884,Z2884⟩⟩,⟨⟨Z376,(R Z4736 u76 76),Z376,Z376⟩,⟨Z1202,(R Z5372 u86 86),Z1202,Z1202⟩,⟨Z2135,Z6332,Z2135,Z2135⟩,⟨(R u63 Z3137 63),Z7029,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,(R (R Z4885 u48 48) u112 112),Z579,Z579⟩,⟨Z1414,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1414,Z1414⟩,⟨Z2313,Z6588,Z2313,Z2313⟩,⟨(R u63 Z3273 63),(R Z7313 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5849 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2653 36),(R Z6734 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3545,(R Z7513 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7550 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z5085 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6777,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3854,Z7777,Z249⟩,⟨(R (R Z1074 u81 81) u86 86),Z5266,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2001,(R Z6091 u116 116),Z2001,Z2001⟩,⟨(R u58 Z2966 58),Z6899,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4773,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u58 Z1295 58),(R Z5418 u90 90),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z6391 u88 88) u116 116),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3201,Z7095,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4921 u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R (R Z5647 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2380,Z6639,Z2380,Z2380⟩,⟨Z3378,(R Z7399 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z7584,Z88⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5116,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 (R u34 Z1820 34) 36),Z5986,(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨(R u102 Z2796 102),(R Z6801 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z7843 u116 116),(R Z294 u86 86)⟩,⟨Z1155,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1155,Z1155⟩,⟨(R u36 Z2036 36),Z6151,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3045 127),(R Z6954 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z473,(R Z4798 u86 86),Z473,Z473⟩,⟨Z1376,Z5463,Z1376,Z1376⟩,⟨Z2236,Z6460,Z2236,Z2236⟩,⟨(R u63 Z3234 63),Z7121,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,(R (R Z4950 u76 76) u86 86),Z695,Z695⟩,⟨Z1506,(R (R Z5704 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6676,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R Z7441 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3722,(R Z7664 u116 116),(R u36 Z148 36)⟩,⟨Z961,(R (R Z5183 u48 48) u112 112),Z961,Z961⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨Z2855,Z6831,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1190,(R Z5351 u86 86),Z1190,Z1190⟩,⟨Z2112,Z6280,Z2112,Z2112⟩,⟨Z3096,Z6985,Z3096,Z3096⟩⟩,⟨⟨Z512,Z4827,Z512,Z512⟩,⟨Z1402,(R Z5519 u90 90),Z1402,Z1402⟩,⟨Z2271,(R Z6522 u116 116),Z2271,Z2271⟩,⟨(R u127 Z3257 127),(R Z7160 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R Z4980 u76 76),Z718,Z718⟩,⟨Z1530,(R (R Z5824 u48 48) u112 112),Z1530,Z1530⟩,⟨Z2594,Z6716,Z2594,Z2594⟩,⟨Z3510,(R Z7497 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3811,Z7703,(R u1 Z199 1)⟩,⟨(R u82 Z998 82),Z5215,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1958 102),Z6054,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6866 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z380,(R Z4744 u76 76),Z380,Z380⟩,⟨Z1235,(R Z5396 u86 86),Z1235,Z1235⟩,⟨Z2143,Z6343,Z2143,Z2143⟩,⟨(R u127 Z3151 127),Z7057,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,(R (R Z4890 u48 48) u112 112),Z586,Z586⟩,⟨Z1438,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1438,Z1438⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨(R u127 Z3295 127),(R Z7329 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5857 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2667 36),Z6739,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3553,(R Z7517 u88 88),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37270 ok37270)
