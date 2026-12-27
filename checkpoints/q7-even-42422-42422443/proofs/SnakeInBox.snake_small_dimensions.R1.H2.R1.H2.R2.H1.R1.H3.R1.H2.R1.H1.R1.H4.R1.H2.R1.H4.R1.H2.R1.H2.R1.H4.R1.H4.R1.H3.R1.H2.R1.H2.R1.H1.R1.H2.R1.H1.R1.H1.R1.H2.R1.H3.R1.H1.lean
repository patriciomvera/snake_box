import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 936852081955274764) (lf 57349)) (node (lf 1315073083908046852) (lf 119858310889496) (lf 101162317971504) (lf 1315073083908046852)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1004418178241675324) (lf 16040911055) (lf 16040911055))) (node (node (lf 756683911430455428) (lf 3473791) (lf 846758097833033748) (lf 756683911430455428)) (node (lf 1540269) (lf 864776896805077020) (lf 7674737348549831868472) (lf 1540269)) (node (lf 64327135158341) (lf 14965571596) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 122610043732050) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161191059) (lf 107214061436974) (lf 882798990016725028) (lf 14161191059)) (node (lf 66524816023593) (lf 1134999473396383784) (lf 990910678565617734) (lf 66524816023593)) (node (lf 138003542139091) (lf 122605479493652) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 990866690986508296) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 1116987275252531216) (lf 882796790993518630) (lf 33537050976269)) (node (lf 1581121) (lf 9298086850338686091310) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 882810541734133802) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 972892977360420872) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335431) (lf 3359067) (lf 111057922768908) (lf 1335431)) (node (lf 127005338443943) (lf 16643981336) (lf 108858899480624) (lf 127005338443943)) (node (lf 100949364644899552838074382) (lf 12818571312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 122610043617348) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 286744) (lf 7453313349478921994260) (lf 15944059559947)) (node (lf 26941189333009) (lf 864785697729937448) (lf 972892980581646392) (lf 26941189333009)) (node (lf 134704470319253) (lf 111057050353676) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018073) (lf 134154915053663) (lf 17249018073) (lf 17249018073))) (node (node (lf 10182981046451145187332) (lf 16644333688) (lf 909824986230177828) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 13825835086) (lf 972892982192259152) (lf 33539064487979)) (node (lf 68725718605909) (lf 107758515421220) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 846751500763267080) (lf 8658067577) (lf 8658067577))) (node (node (lf 990895282853224602) (lf 819734303461523472) (lf 882796793678037030) (lf 990895282853224602)) (node (lf 614467) (lf 117660227125306) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 107758515421232) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 936830091722391564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 134148204101644) (lf 4630683653)) (node (lf 26940786647049) (lf 1135026961187029016) (lf 120960775323696) (lf 26940786647049)) (node (lf 1513262256791076880) (lf 1004403881100640264) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798484) (lf 990900776048754758) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706443) (lf 878301994170105896) (lf 7748524305053594992660) (lf 13892706443)) (node (lf 133603213598867) (lf 117659019165736) (lf 9002947960054632546364) (lf 133603213598867)) (node (lf 9003002018649834291348) (lf 134148203995148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846119099) (lf 846751500762972168) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 94567663861776) (lf 945863679390810148) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 954868685662224448) (lf 134154915053676) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 120952655151140) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 7453313342881852227592) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 9150539902853831098384) (lf 118758664699946) (lf 1269911)) (node (lf 5839052807) (lf 138552290541646) (lf 5839052807) (lf 5839052807)) (node (lf 1876137) (lf 134153237332016) (lf 1876137) (lf 1876137)) (node (lf 3522871) (lf 134148203511820) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 6789149498030877360148) (lf 11208302727)) (node (lf 96218878664843) (lf 963864888726962204) (lf 9002956961756329164850) (lf 96218878664843)) (node (lf 120410953392339) (lf 118756383383560) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147495) (lf 111057922941002) (lf 8121147495) (lf 8121147495))) (node (node (lf 114909770817673) (lf 113261241720910) (lf 8117513229723985657876) (lf 114909770817673)) (node (lf 135802102669479) (lf 864783493874843688) (lf 972892981386952772) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1004411578487455764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245757) (lf 7748299118475156291592) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 6715371526736136437776) (lf 945870276460675108) (lf 6107144219)) (node (lf 139100905906333) (lf 138550008840288) (lf 139100905906333) (lf 139100905906333)) (node (lf 843877) (lf 1004411579695415334) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 882780301003620360) (lf 3178773) (lf 3178773))) (node (node (lf 4362346521) (lf 783718697226534936) (lf 118758665191466) (lf 4362346521)) (node (lf 180324605132808) (lf 864791190456238134) (lf 180324605132808) (lf 180324605132808)) (node (lf 1126030764498567338) (lf 882810542673657912) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227973) (lf 14495907852) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 118760409694220) (lf 90119)) (node (lf 1368103) (lf 11677319192) (lf 1098981670956531760) (lf 1368103)) (node (lf 14832771269) (lf 963886874932985940) (lf 14832771269) (lf 14832771269)) (node (lf 2105553) (lf 105015977803836) (lf 2105553) (lf 2105553))) (node (node (lf 92368641532038) (lf 878297594512916496) (lf 936830091722620948) (lf 92368641532038)) (node (lf 61026184060967) (lf 954848889352650780) (lf 891813888537444408) (lf 61026184060967)) (node (lf 51132995510293) (lf 105015306240012) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583224) (lf 122609640243282) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14161240211) (lf 13087752250) (lf 97859890708516) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 837765199745728558) (lf 7748569370736682729546) (lf 11511308765289750265880)) (node (lf 120410684874907) (lf 105014500835364) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 6789149491433807593480) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 783705506442493968) (lf 6936804525309719674918) (lf 85837127663781805736280084)) (node (lf 96718788228421268019740704) (lf 1135002771931267118) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990819) (lf 936842187357421610) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 990910674404868104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3244381) (lf 990906273405468684) (lf 1335443)) (node (lf 8486322024707362447522) (lf 1116992771199516696) (lf 990902974870536240) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 666607518017028104) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 107759388057668) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094170578948) (lf 136350381572120) (lf 8117396136133673811988) (lf 1206980094170578948)) (node (lf 1369129474381430824) (lf 94569275064360) (lf 990910677626093624) (lf 1369129474381430824)) (node (lf 134704738771141) (lf 122609640030220) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615707) (lf 122610311331932) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 16913031292) (lf 891813885987192868) (lf 954848892909928580)) (node (lf 103916399648939) (lf 1409120) (lf 990910679236706384) (lf 103916399648939)) (node (lf 53332555767837) (lf 122608834625572) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 936823494652854280) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 7822284257551779889168) (lf 7748569350945473429542) (lf 270359)) (node (lf 1663171) (lf 138550948364346) (lf 1663171) (lf 1663171)) (node (lf 2023655) (lf 111063492804656) (lf 2023655) (lf 2023655)) (node (lf 3440943) (lf 81371108376588) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 801722100888141844) (lf 13221666949)) (node (lf 10920724719606218145800) (lf 92369446043676) (lf 1098999263142838320) (lf 10920724719606218145800)) (node (lf 1712273) (lf 891817738707189768) (lf 1712273) (lf 1712273)) (node (lf 139104664576213) (lf 1098987173548294214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842263877932630150) (lf 981891932425502760) (lf 9002902902068126203924) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 7084369471799921393704) (lf 7748524331441874059332) (lf 1089973376418857106)) (node (lf 12617996332616565440534) (lf 122605478903828) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727732019293) (lf 945830694041518088) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 954842291477086224) (lf 1098986069003108388) (lf 14429905047)) (node (lf 68723839311931) (lf 1116998272247857216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 14966161444) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 8117396129536604045320) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 7674728333653995716650) (lf 1237135)) (node (lf 118211393151111) (lf 136353669906516) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 882810542271004722) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 118758396182540) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 7748380189865518874644) (lf 11208417415)) (node (lf 129204227498123) (lf 1135001674567352348) (lf 1098976173398786098) (lf 129204227498123)) (node (lf 120410819158163) (lf 1004423672310235144) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 945870277333106768) (lf 7986667575) (lf 7986667575))) (node (node (lf 114359947894926) (lf 117660831809622) (lf 118757188796436) (lf 114359947894926)) (node (lf 9076653869361651925158) (lf 7896134297435675148328) (lf 990910678431400004) (lf 9076653869361651925158)) (node (lf 136354006221012) (lf 936830092729516052) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224522429) (lf 9002677715489687502856) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361547) (lf 756683908678221840) (lf 1098992666072973348) (lf 10537361547)) (node (lf 9298023808194401632412) (lf 105564793733166) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876647) (lf 1004418176765280294) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 9002902895471056437256) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 927833887449874456) (lf 936846584397054000) (lf 6510092321)) (node (lf 58829979607051) (lf 927841585239539766) (lf 58829979607051) (lf 58829979607051)) (node (lf 200119438647402) (lf 909832140437930040) (lf 200119438647402) (lf 200119438647402)) (node (lf 3162439) (lf 936846584397053964) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 118760543928332) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 12214255640) (lf 945863679390810160) (lf 56628540203047)) (node (lf 14765605060) (lf 981902372954128470) (lf 14765605060) (lf 14765605060)) (node (lf 8255348851) (lf 909834889686761540) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812045835) (lf 878301992559493136) (lf 81371108605972) (lf 1812045835)) (node (lf 131403384971431) (lf 9150566931048665137180) (lf 8117477220718175928376) (lf 131403384971431)) (node (lf 119311307530437) (lf 122607894986764) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 120960776134748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496403) (lf 13825065027) (lf 108856349163556) (lf 15944596496403)) (node (lf 136902151184553) (lf 963865989312331822) (lf 972892981789605962) (lf 136902151184553)) (node (lf 8191345281055680184474) (lf 12818186276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 972868788104249352) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 105562780467216) (lf 7674674288259443916838) (lf 121506572230805)) (node (lf 869299194305118368) (lf 116560447045686) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 990896932791222314) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 9003001974662858768392) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3318163) (lf 990907372917112844) (lf 872488965)) (node (lf 1384489) (lf 1135012667535654936) (lf 118761215098928) (lf 1384489)) (node (lf 8781650092566125297806) (lf 122604673597448) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867123) (lf 1099000917779185732) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 7305793440084505690132) (lf 5301739535)) (node (lf 32439284424723) (lf 7084333443002902364200) (lf 9003002001051137835064) (lf 32439284424723)) (node (lf 121510330671253) (lf 14967046156) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 134148204101727) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558702747780) (lf 113262784675918) (lf 118759604289572) (lf 116558702747780)) (node (lf 138001394393259) (lf 927841590339813430) (lf 9003002014245277368400) (lf 138001394393259)) (node (lf 12839366271999406669852) (lf 114355585286180) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050817) (lf 74774038839304) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 9298023783451228373008) (lf 9002956955159259398182) (lf 188431)) (node (lf 11953940565910645915652) (lf 119859653066816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 14497079344) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 107756703219724) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 909808493555646484) (lf 4764803079)) (node (lf 12416524425) (lf 8043537106642709839900) (lf 7674728338052042227762) (lf 12416524425)) (node (lf 63228026216531) (lf 909801897895477256) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461525) (lf 945866978798223434) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175837705) (lf 107214062059566) (lf 909808495837659156) (lf 26939175837705)) (node (lf 31339772698647) (lf 9297978760649094119464) (lf 7748542345840383574084) (lf 31339772698647)) (node (lf 135804250415315) (lf 105013292957716) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926889492541) (lf 1098953083653816328) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31337759285257) (lf 85771570872336) (lf 108858899480612) (lf 31337759285257)) (node (lf 106115557187741) (lf 981901278542774356) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 105014500917286) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 8117414143935113560072) (lf 3195149) (lf 3195149))) (node (node (lf 1826959) (lf 94568469200920) (lf 882798992701292586) (lf 1826959)) (node (lf 1035945575395639430) (lf 14630518874) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 945860937054306354) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 945849385739436044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3187075) (lf 9002758786880050085908) (lf 1122313)) (node (lf 8633859947400709554314) (lf 105563585773596) (lf 7453367412465659838520) (lf 8633859947400709554314)) (node (lf 8043744303020015894674) (lf 1098983321566609416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 122610043715664) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 138550009159804) (lf 91262686642212) (lf 1543675923)) (node (lf 1515577) (lf 9298086847040151207976) (lf 9003002007648207601732) (lf 1515577)) (node (lf 16644776150) (lf 118760074805268) (lf 16644776150) (lf 16644776150)) (node (lf 9445872513900345000124) (lf 801715503818375176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 11543904272) (lf 1098993765584617508) (lf 14698111123)) (node (lf 532543) (lf 136351119769646) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 8117477194329896861704) (lf 3490073) (lf 3490073))) (node (node (lf 105563922071696) (lf 1134999473395925016) (lf 846777889042399280) (lf 105563922071696)) (node (lf 12175328519691862294538) (lf 927847082797678656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 1004418177973239864) (lf 7449927727) (lf 7449927727)) (node (lf 3375433) (lf 882806686598234124) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 936859778536783884) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 14227767320) (lf 1098986069003108400) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 1135026961187078234) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 107213658325016) (lf 9002812830075578630164) (lf 5033517067)) (node (lf 1071961176664260774) (lf 9298275991627431346204) (lf 972891881070002232) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 107758515421196) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283609) (lf 14497079404) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980732527781374738436) (lf 14631329882) (lf 14495907876) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 1135002775152721966) (lf 990910678834053194) (lf 136351858475176)) (node (lf 1810525) (lf 105015708942372) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 7748398197666958622728) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 9664462864) (lf 7674728331454972461094) (lf 121508719763613)) (node (lf 1153027620231119008) (lf 138550679928886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 105015306240048) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 828743699054886924) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 14496399372) (lf 1409392645)) (node (lf 31339370061863) (lf 981901273039798296) (lf 118761349333040) (lf 31339370061863)) (node (lf 6510223439) (lf 105012487651336) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389332) (lf 1004418178912763974) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 878297596123529256) (lf 972885281584218132) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 102265856147496) (lf 9002893916859104002108) (lf 11289920815357025861650)) (node (lf 8117540287063797563540) (lf 12818677772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315739) (lf 747672307484426248) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 117658683703382) (lf 118759872757796) (lf 3691192343)) (node (lf 138001260044443) (lf 1135007173199233078) (lf 1098997070428012626) (lf 138001260044443)) (node (lf 121510733455517) (lf 14497079332) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 9298086833846011674640) (lf 828755793683021866) (lf 1319063)) (node (lf 1630279) (lf 117661569302606) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 122610311200816) (lf 2040039) (lf 2040039)) (node (lf 3326259) (lf 115454224138252) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 990873288056274964) (lf 4764917767)) (node (lf 58827831894059) (lf 11544002588) (lf 972886383109128242) (lf 58827831894059)) (node (lf 102157552558725185994768402) (lf 945860934235734024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 122610043666506) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 44533509398537) (lf 107214598930486) (lf 8117504222524730900500) (lf 44533509398537)) (node (lf 101717107957927) (lf 9150422822457658785832) (lf 7748569367438147846212) (lf 101717107957927)) (node (lf 135804116164807) (lf 882786897200971796) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 6936642379230459625480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 9150287701274697891856) (lf 118760812396580) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 117659287683158) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600452128) (lf 860288695038050342) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 7674728314962298044424) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 981870486713761816) (lf 972891880130478122) (lf 2214830097)) (node (lf 5436399625) (lf 16912449632) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 1004423675128807474) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 103358119936012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2751668233) (lf 3539325) (lf 8117333085738890510356) (lf 2751668233)) (node (lf 12617883818) (lf 119857237147676) (lf 8117450199120411656248) (lf 12617883818)) (node (lf 1744981) (lf 81370235961356) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1098992666073096272) (lf 16577781943) (lf 16577781943))) (node (node (lf 82814444134824463330082835) (lf 11677491246) (lf 936839987327189028) (lf 82814444134824463330082835)) (node (lf 31339772715033) (lf 963862685677174824) (lf 972891882009526342) (lf 31339772715033)) (node (lf 104576584825608357357961290) (lf 1004423673115541524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 909801896485879816) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 954857688666898448) (lf 120953527566372) (lf 1286173)) (node (lf 1581247) (lf 819750796135940142) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 1099000915765919782) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 972891877848776712) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 102266124582936) (lf 936849882931986480) (lf 417827)) (node (lf 13893197963) (lf 954876377143345230) (lf 13893197963) (lf 13893197963)) (node (lf 1958095) (lf 122607895412792) (lf 1958095) (lf 1958095)) (node (lf 3162443) (lf 118759604289548) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 118759872757772) (lf 90117)) (node (lf 1315106069458231330) (lf 11543511064) (lf 1098979471933243440) (lf 1315106069458231330)) (node (lf 14027415749) (lf 1117005965339394126) (lf 14027415749) (lf 14027415749)) (node (lf 16040911023) (lf 118760075132988) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174032212100) (lf 3506559) (lf 882786895388868628) (lf 79174032212100)) (node (lf 1433647) (lf 927827291588378652) (lf 7748524324844804292664) (lf 1433647)) (node (lf 46734814781461) (lf 105014500835340) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122617) (lf 990907373118521426) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013723795) (lf 12214255651) (lf 936842186350477348) (lf 12013723795)) (node (lf 66524816023577) (lf 9298275998224501112872) (lf 118760544239686) (lf 66524816023577)) (node (lf 121510733439131) (lf 1098983322371915796) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 74774038741000) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1135001673762045968) (lf 936839987327270950) (lf 51129237020685)) (node (lf 35738222010417) (lf 9298122879135705120814) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 882798991828877354) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 8117513223126915891208) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597575) (lf 3391835) (lf 1098989367538040844) (lf 1597575)) (node (lf 100616656707719) (lf 16912449560) (lf 1098987168514752560) (lf 100616656707719)) (node (lf 114912858300615) (lf 14497079391) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 990899676537126980) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 548888) (lf 7674674278363839266836) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 927836092513239080) (lf 8117513249515194957880) (lf 35737416622097)) (node (lf 121510599237829) (lf 114355585286156) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249018041) (lf 134155385634932) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670547) (lf 16643981379) (lf 118759201587236) (lf 117108525670547)) (node (lf 94905178124558541550665770) (lf 14228488276) (lf 8117513262709334491216) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 122608700391460) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067553) (lf 882780298319101960) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282651873428) (lf 9150404794865009737744) (lf 9002893904764476096550) (lf 990895282651873428)) (node (lf 680003) (lf 119859250413626) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122608700391472) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 945837291111350284) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 747678904554389524) (lf 4630814725)) (node (lf 31338833158153) (lf 136347495694360) (lf 14496399408) (lf 31338833158153)) (node (lf 1712335) (lf 882810539452432392) (lf 1712335) (lf 1712335)) (node (lf 13724936103172250566740) (lf 1004423676470984774) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222791) (lf 927848736896958504) (lf 972886381095862292) (lf 11745222791)) (node (lf 837769598262853778) (lf 11275075624) (lf 990910677894529084) (lf 837769598262853778)) (node (lf 1761367) (lf 134155384815628) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 882780298318807048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 9663873040) (lf 118760409694244) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 963875884916981824) (lf 1098999263142969436) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 122610311200804) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 7674674271766769500168) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 9298113855443775946768) (lf 9002812842170206535722) (lf 1269903)) (node (lf 47834057990151) (lf 117661971955796) (lf 47834057990151) (lf 47834057990151)) (node (lf 16711983273) (lf 134148203995184) (lf 16711983273) (lf 16711983273)) (node (lf 3211577) (lf 828753594659684364) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 7231871355800711905300) (lf 13355786375)) (node (lf 129204361732267) (lf 981879287236476956) (lf 990910677223440434) (lf 129204361732267)) (node (lf 133605092925651) (lf 122610043125768) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 1098989372571549770) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170760) (lf 113262785298510) (lf 945837292856688660) (lf 87970662170760)) (node (lf 100617327796375) (lf 9150449844055423057960) (lf 8117513256112264724548) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 909832138022010900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067049149) (lf 972858892499451912) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107127819) (lf 7084306408210998558736) (lf 118761215098916) (lf 6107127819)) (node (lf 864795044787617948) (lf 1135043457082949752) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 876645) (lf 936853736994242598) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 9002893888271801679880) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 11274616856) (lf 1098997067743658026) (lf 6509830169)) (node (lf 180325276237832) (lf 9150449851752004452406) (lf 180325276237832) (lf 180325276237832)) (node (lf 1639378441399517284) (lf 1004410481391730744) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260741) (lf 120952453464076) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 990899676335603724) (lf 155655)) (node (lf 30239724216359) (lf 927837185984806936) (lf 891820483057057840) (lf 30239724216359)) (node (lf 120960239354052) (lf 981901273442500692) (lf 120960239354052) (lf 120960239354052)) (node (lf 17181819088) (lf 891820491177246788) (lf 17181819088) (lf 17181819088))) (node (node (lf 92368641532036) (lf 9663963152) (lf 945837291111579668) (lf 92368641532036)) (node (lf 91277957943850287122169870) (lf 9298113862040845713436) (lf 9002902921859335503928) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 97862910623756) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623416) (lf 1098993770618060882) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161436819) (lf 12886237248) (lf 101158828245028) (lf 14161436819)) (node (lf 106115288719529) (lf 864786797510000686) (lf 972891882277961802) (lf 106115288719529)) (node (lf 138003407855771) (lf 122606686879780) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 7231871349203642138632) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 7231952430489609371686) (lf 85837127663781805736280076)) (node (lf 106115557171361) (lf 102266795671606) (lf 106115557171361) (lf 106115557171361)) (node (lf 1597603) (lf 1004418177033715754) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 118756383490056) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3277149) (lf 114356457701388) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1135007169977434136) (lf 111057922768944) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 1004384089891045384) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 122608700719172) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930116) (lf 878294296783290396) (lf 828743702544842772) (lf 1206980094371930116)) (node (lf 1369121227842846736) (lf 1116987276863143976) (lf 118759604715576) (lf 1369121227842846736)) (node (lf 119311307415701) (lf 14496030732) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 1098999263142862940) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747794) (lf 927848737836482614) (lf 909828284765110308) (lf 116558702747794)) (node (lf 103916399648923) (lf 16644407416) (lf 118761215328336) (lf 103916399648923)) (node (lf 68725987057693) (lf 111063492804644) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 945830694041813000) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 8043645186436697161744) (lf 972891879862042662) (lf 778273)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 1892551) (lf 111057050353712) (lf 1892551) (lf 1892551)) (node (lf 3211569) (lf 1098959680723648524) (lf 3211569) (lf 3211569)))) (node (node (node (lf 107762072748165) (lf 3457387) (lf 828743699055018004) (lf 107762072748165)) (node (lf 101716168335497) (lf 7084306414808068325404) (lf 134148204101680) (lf 101716168335497)) (node (lf 1728595) (lf 891787499385962504) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1098987168514957382) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 107213658783784) (lf 7674755343157132083220) (lf 1187857)) (node (lf 8929061901273685835922) (lf 7600878305864728363048) (lf 972886384317087812) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 860278798225293332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 118756382703624) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870385950048390) (lf 79171279847440) (lf 936857579513495588) (lf 963870385950048390)) (node (lf 68723570860061) (lf 1135012670757371968) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 134153237332004) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 828737105475076104) (lf 3260681) (lf 3260681))) (node (node (lf 1564823) (lf 1116971880478933008) (lf 7748515309948968140842) (lf 1564823)) (node (lf 1035945575865442498) (lf 138552693194836) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449976939) (lf 1004410480989077554) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 990883183660941324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 972868788909555732) (lf 13355901063)) (node (lf 129205167055019) (lf 95667980976156) (lf 7231970454783723536440) (lf 129205167055019)) (node (lf 133605361377491) (lf 105012488142856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1004418179583852624) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 119859855065178) (lf 1098997066267262996) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 8043708250025619996712) (lf 118760410021956) (lf 9076653869361651925142)) (node (lf 14564376788) (lf 1004417076045676564) (lf 14564376788) (lf 14564376788)) (node (lf 139104664395965) (lf 747672307484622856) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 9150341744470226436112) (lf 118761349333028) (lf 12550643867)) (node (lf 1135011022429847708) (lf 113261375242286) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942183) (lf 118760074952742) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 7674755336560062316552) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 963862685005709336) (lf 945853783786012720) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 963870382258569270) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 1004413779926663224) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260743) (lf 118759201587212) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 990900775847247884) (lf 1106053)) (node (lf 56628003266567) (lf 12482723864) (lf 118760409694256) (lf 56628003266567)) (node (lf 14765654212) (lf 9298140915524447191126) (lf 14765654212) (lf 14765654212)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 927848735286345744) (lf 1098959680723877908) (lf 2885787659)) (node (lf 131403384971407) (lf 9298140883638609985564) (lf 909828287046959160) (lf 131403384971407)) (node (lf 134704738771155) (lf 105015977410572) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130777) (lf 120960775348316) (lf 16712130777) (lf 16712130777))) (node (node (lf 46731190509587) (lf 13826023502) (lf 111055640854564) (lf 46731190509587)) (node (lf 105565532897448) (lf 981880387821846574) (lf 8117513259410799607882) (lf 105565532897448)) (node (lf 9224371956933029675162) (lf 14965669924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 8117315064743311228936) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 113259361976336) (lf 972878685722312742) (lf 121508719730843)) (node (lf 1153027620231151800) (lf 117659958689846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1004423674591936554) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 1098953083654602760) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 115455969345548) (lf 1409359877)) (node (lf 26940786663461) (lf 113256140750872) (lf 990906273405468720) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 860278797419986952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415253) (lf 909835982755938374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154239499) (lf 107212853477404) (lf 7453367392674450538516) (lf 3154239499)) (node (lf 11289668611578869858322) (lf 783718700582027304) (lf 1098979471933669432) (lf 11289668611578869858322)) (node (lf 134705007206549) (lf 120959097602060) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 134155384815724) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 981901280086278228) (lf 990893079265738788) (lf 1237015)) (node (lf 138001394393243) (lf 963870387358842934) (lf 1098992666073202768) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 115461539381284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105593) (lf 1098953083654111240) (lf 2105593) (lf 2105593))) (node (node (lf 778263) (lf 8043708236831480463376) (lf 990910676418134054) (lf 778263)) (node (lf 15369674949) (lf 12885688384) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 14967046192) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 108856349065228) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 936830091722522644) (lf 2617368583)) (node (lf 101166412513416) (lf 756690505747988508) (lf 972885283597484082) (lf 101166412513416)) (node (lf 50033618214931) (lf 1004413776705437704) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513108) (lf 118760812396607) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361882121) (lf 1409187) (lf 9002920916466635718676) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 7084387486198430908456) (lf 972888583340376132) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1004400583371014164) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 666607514057605128) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330320810210796666888) (lf 7822122127965194256400) (lf 1098987168514752548) (lf 10330320810210796666888)) (node (lf 139101174472891) (lf 116559776055380) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 122606686961702) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 9002857859474782650376) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 783712100156669976) (lf 9002893906963499352106) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004418177570586674) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 118758664650764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 6789167512429386874900) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 113260167282716) (lf 7674728341350577111096) (lf 8633913990596238000266)) (node (lf 8929188018558074372242) (lf 1098953083654496264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 990906273606893648) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 138551552737404) (lf 828753594659684388) (lf 3422724115)) (node (lf 35737953558569) (lf 954855486422417448) (lf 1098986069003436100) (lf 35737953558569)) (node (lf 16644776148) (lf 118757188689940) (lf 16644776148) (lf 16644776148)) (node (lf 1153060609606779068) (lf 828737101985251336) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111115) (lf 819749699845537808) (lf 120960775323684) (lf 14698111115)) (node (lf 516155) (lf 138550143057966) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 122606687453222) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 909801898767892488) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 95669054717976) (lf 882806686598234160) (lf 303139)) (node (lf 99740291233317385788735498) (lf 9298086860234290741312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 118760075100216) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 891813885987192844) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 945866977925742604) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 14362001432) (lf 936857579513495600) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1004418178778546244) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 11544059928) (lf 6936804515414115024916) (lf 11476787339)) (node (lf 1071961176664260750) (lf 783720904437121064) (lf 8117504242315940200504) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 122608700391436) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114393) (lf 14496399455) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182981046451145187346) (lf 1335392) (lf 120952453464100) (lf 10182981046451145187346)) (node (lf 1116998273120780456) (lf 12215222326) (lf 118760812675146) (lf 1116998273120780456)) (node (lf 53332555817045) (lf 122607894986788) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 972870987127537672) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 136349106503696) (lf 7748515307749944885286) (lf 121508719730837)) (node (lf 1597507) (lf 105565599039546) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 105015708942384) (lf 6778560549) (lf 6778560549)) (node (lf 3457321) (lf 882786895388639244) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 134154915053580) (lf 2483134469)) (node (lf 26940786663433) (lf 1135023662652096536) (lf 990907372917112880) (lf 26940786663433)) (node (lf 5436465169) (lf 122604673695752) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 118760544919622) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 11274616867) (lf 882786898073387028) (lf 11745239183)) (node (lf 102816619585683) (lf 105564391079976) (lf 972886383780216892) (lf 102816619585683)) (node (lf 9003002018649834406036) (lf 7248535564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 765686706262343688) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 117660831187030) (lf 891820483057057828) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 864793394579767354) (lf 990907373990936658) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 14496292900) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 6936804508817045258248) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 7896161305839299887120) (lf 846770192460939306) (lf 1319055)) (node (lf 5839118407) (lf 119860592590926) (lf 5839118407) (lf 5839118407)) (node (lf 1892521) (lf 12818677808) (lf 1892521) (lf 1892521)) (node (lf 3359031) (lf 14495809548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 81371108507668) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 819749700650844188) (lf 9002902918560800620594) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 945830694914506760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 990902981514461258) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907356971112272592904) (lf 107214867365946) (lf 936830093601931284) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 7600923341861002149928) (lf 972891881875308612) (lf 101717107957911)) (node (lf 118211661586583) (lf 1004410478975811604) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 7231790284410349322248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345582600) (lf 9297861653864642740240) (lf 990902974870536228) (lf 10330428900450345582600)) (node (lf 106115557073053) (lf 119858310938714) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450695200) (lf 882810541465698342) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 7748515291257270468616) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 85768349646872) (lf 8117504234619358806058) (lf 4362346525)) (node (lf 5436383241) (lf 138555109113976) (lf 5436383241) (lf 5436383241)) (node (lf 16846250187) (lf 122607492759602) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 107756703318028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 765693307761541140) (lf 79790579942186610048679940)) (node (lf 1417386) (lf 10469769244) (lf 882806689282687032) (lf 1417386)) (node (lf 51132995625029) (lf 122605478772748) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 1099000918584492112) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 13087653934) (lf 118758396182564) (lf 10134659219)) (node (lf 66524279136297) (lf 9298122875837170237480) (lf 8117504250012521594950) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 81371108728852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 936823494652755976) (lf 1056863) (lf 1056863))) (node (node (lf 15944730714125) (lf 963864887921655824) (lf 1098999263142838308) (lf 15944730714125)) (node (lf 1564859) (lf 9297978763947629002798) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 105014769352746) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 8117504215927661133832) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 105564659515416) (lf 945857082320945200) (lf 1368227)) (node (lf 15772377291) (lf 963883576398102606) (lf 15772377291) (lf 15772377291)) (node (lf 1958063) (lf 1098983324787834936) (lf 1958063) (lf 1958063)) (node (lf 3244363) (lf 990893079265738764) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 909834881834975244) (lf 155653)) (node (lf 10773348921001831055364) (lf 136350985551896) (lf 118759872757808) (lf 10773348921001831055364)) (node (lf 14832771275) (lf 1135020364117311566) (lf 14832771275) (lf 14832771275)) (node (lf 16040714415) (lf 122610043551804) (lf 16040714415) (lf 16040714415))) (node (node (lf 756683911430455428) (lf 107212047581200) (lf 891794094777827348) (lf 756683911430455428)) (node (lf 26941189349415) (lf 9298086840443081441308) (lf 972886383511781432) (lf 26941189349415)) (node (lf 64327135158293) (lf 105014769303564) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623476) (lf 1004423677276291154) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14161207443) (lf 12215148598) (lf 118758664650788) (lf 14161207443)) (node (lf 66524279021593) (lf 11678351406) (lf 1098997069622706246) (lf 66524279021593)) (node (lf 138003542139035) (lf 1098959680724262932) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 1098953083654012936) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 95667175669776) (lf 118758396264486) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 981880382721572910) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 1004410480452206634) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 945830695786921992) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3490139) (lf 945870276460675084) (lf 1204363)) (node (lf 100617059360903) (lf 864791188308672536) (lf 936859778536783920) (lf 100617059360903)) (node (lf 131405666967755) (lf 122610311200831) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206973497100812292) (lf 1597464) (lf 7748461254658811691028) (lf 1206973497100812292)) (node (lf 35737416572945) (lf 954857690277511208) (lf 945857084065988664) (lf 35737416572945)) (node (lf 134705007239381) (lf 115461539381260) (lf 134705007239381) (lf 134705007239381)) (node (lf 16711884985) (lf 120959097733212) (lf 16711884985) (lf 16711884985))) (node (node (lf 117108525670533) (lf 16644595832) (lf 1098976173398310948) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 14362706006) (lf 945870278205522000) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 108864469516324) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 891787497708060680) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282853224596) (lf 9297978747454954586128) (lf 972888581327110182) (lf 990895282853224596)) (node (lf 1614019) (lf 12483035194) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 108864469516336) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 118757188075532) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 765693303332306964) (lf 10000343173)) (node (lf 31339370061833) (lf 138546787385368) (lf 134154915053616) (lf 31339370061833)) (node (lf 14027448465) (lf 882780300131205128) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 108858899685446) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 954870334661230632) (lf 8117459186528457113620) (lf 13892706439)) (node (lf 1089973376620322978) (lf 136350717116456) (lf 118759873151036) (lf 1089973376620322978)) (node (lf 65426781003847) (lf 105013292859412) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 909801896485683208) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 819734300642705424) (lf 990899676335603748) (lf 12282159239)) (node (lf 1548349) (lf 981890283426496576) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 12818677796) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 7748461248061741924360) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 981863890047156240) (lf 972878685990748202) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 119860995244116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2039977) (lf 134155384815664) (lf 2039977) (lf 2039977)) (node (lf 3277113) (lf 936839987327189004) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 7305658332095684329492) (lf 11208351879)) (node (lf 102815948431499) (lf 94568469757980) (lf 1098997068280528946) (lf 102815948431499)) (node (lf 118211795902611) (lf 990896930509520904) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 1098989367538212938) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155233928) (lf 116559776604244) (lf 9002956945263654748180) (lf 936836693155233928)) (node (lf 135801968418983) (lf 9298023796645367906344) (lf 945863681135755332) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 909808494965243924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 8117233999950018412552) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107389979) (lf 7600815242275805528080) (lf 990906273405468708) (lf 6107389979)) (node (lf 1135012671898730668) (lf 100067235512366) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942181) (lf 936839988334166054) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 7748524298456525225992) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 819747494782369816) (lf 846774590507466800) (lf 4362346513)) (node (lf 180325276221448) (lf 9298023804341949300790) (lf 180325276221448) (lf 180325276221448)) (node (lf 1639378441399517284) (lf 891817741928415288) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293509) (lf 7248150540) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 107759387836428) (lf 155659)) (node (lf 25841275035655) (lf 95663954444312) (lf 909834881834975280) (lf 25841275035655)) (node (lf 13960298692) (lf 9298140914424935563348) (lf 13960298692) (lf 13960298692)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 9664225296) (lf 118757188304916) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 9298122869240100470812) (lf 7674755362948341383224) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 122607492284428) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693423836756607032) (lf 1098993765584724050) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 103358119936036) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 927837192293302318) (lf 936859780415881290) (lf 136902151184567)) (node (lf 138003407790235) (lf 105014769303588) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 7305658325498614562824) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 7305739406784581795878) (lf 85837127663781805736230924)) (node (lf 141300197728441) (lf 105565330604086) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 118760074985514) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 1098997065461956616) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3293533) (lf 1098992666072973324) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 105559559241752) (lf 1098989367538040880) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 105012487553032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 13087506460) (lf 9002839851673342902292) (lf 1171471)) (node (lf 1369129474381381648) (lf 1135001675372658728) (lf 1098997068683182136) (lf 1369129474381381648)) (node (lf 134704738771093) (lf 14497079308) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332443) (lf 1099000919389798492) (lf 8255332443) (lf 8255332443))) (node (node (lf 116558232961156) (lf 107214598307894) (lf 936849882931986468) (lf 116558232961156)) (node (lf 138001394393267) (lf 16912842876) (lf 1098997070293794896) (lf 138001394393267)) (node (lf 68725718556701) (lf 111057050353700) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 118756382998536) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 864770299735310352) (lf 9002947947960004640806) (lf 221207)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 114355585286192) (lf 1892519) (lf 1892519)) (node (lf 3244337) (lf 3221520396) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3178861) (lf 882786895388770324) (lf 1105927)) (node (lf 12416524455) (lf 7600815248872875294748) (lf 9002839868166017318962) (lf 12416524455)) (node (lf 50033618231379) (lf 1004411577682149384) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 1099000917913403462) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854093) (lf 1135014319756378152) (lf 972888580119150612) (lf 26939175854093)) (node (lf 1499191) (lf 819747497601056808) (lf 891820485607211076) (lf 1499191)) (node (lf 12618104422856248573974) (lf 1004393986301149204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558109) (lf 990866690986311688) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 31337759301653) (lf 1116971880478343184) (lf 118760543928356) (lf 31337759301653)) (node (lf 68723839311901) (lf 954876382243618894) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 134148203995172) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 9002839845076273135624) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 1134986279256850448) (lf 972885283060613162) (lf 1826967)) (node (lf 963883583311200390) (lf 14362083414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255283307) (lf 1004411580500721714) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 1098969576328445964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 8117315071340380995604) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 100066027552796) (lf 9002857885863061717048) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 74774039224328) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 118761216008272) (lf 16712130791) (lf 16712130791))) (node (node (lf 114359947894920) (lf 11544060000) (lf 990873289130475540) (lf 114359947894920)) (node (lf 9076653869361651826838) (lf 927833888658145320) (lf 1098997069488488516) (lf 9076653869361651826838)) (node (lf 136354006221012) (lf 945837291984273428) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153060609606975708) (lf 765686706262540296) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 9297915697060171284496) (lf 990907372917112868) (lf 14698127515)) (node (lf 1135012671898615964) (lf 116559910174766) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 942187) (lf 122610043371558) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 7748542312855034740744) (lf 3408153) (lf 3408153))) (node (node (lf 12953329821) (lf 92365419511832) (lf 118759201587248) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 1116992771199860790) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 200119438647396) (lf 1004417078461595704) (lf 200119438647396) (lf 200119438647396)) (node (lf 3293511) (lf 1098976173398310924) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 108858899480588) (lf 1138821)) (node (lf 56628540137479) (lf 12885426200) (lf 990899676335603760) (lf 56628540137479)) (node (lf 1695823) (lf 1135024762163822678) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 963877532305375248) (lf 7748434233061047418900) (lf 5033271307)) (node (lf 131403384938639) (lf 1116978477548699676) (lf 9002920936257845018680) (lf 131403384938639)) (node (lf 119311307530389) (lf 103360468844556) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130745) (lf 122610312216668) (lf 16712130745) (lf 16712130745))) (node (node (lf 46731190542357) (lf 14228676692) (lf 114354578391076) (lf 46731190542357)) (node (lf 1116998273120780456) (lf 95669055127598) (lf 945866979670638666) (lf 1116998273120780456)) (node (lf 9224371956933029609626) (lf 105015306240036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 765686706665242632) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 116557896908816) (lf 8117396146029278461990) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 12214599734) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693605) (lf 105014769844266) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 81366276538380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 1098993765584617484) (lf 2483101701)) (node (lf 31338833174565) (lf 1117005965339246616) (lf 114356457701424) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 936857580520210502) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301985295) (lf 94569275613224) (lf 7674728321559367811092) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 9297942731852075089960) (lf 972885284268572732) (lf 11289920815357227327522)) (node (lf 134704470204565) (lf 120952655151116) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 666607512983797768) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 116561319559252) (lf 101162317971492) (lf 1677910035)) (node (lf 102816351084699) (lf 100067101638710) (lf 990910679370924114) (lf 102816351084699)) (node (lf 12839492372788973043740) (lf 115455096930340) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249018049) (lf 6789203534629336137736) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 927820694518611984) (lf 118758396756006) (lf 86441664369572614215221262)) (node (lf 14295801989) (lf 136352327729216) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 120959097602096) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 111055640756236) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 945837291111481364) (lf 4764852231)) (node (lf 1400875) (lf 9150341751067296202780) (lf 882803390747803698) (lf 1400875)) (node (lf 63228026183699) (lf 936853734980976648) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863588) (lf 118760813355082) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 26940249612301) (lf 1597612) (lf 7748569341049868779540) (lf 26940249612301)) (node (lf 93696104730989123407855638) (lf 7822257249148155150376) (lf 909834884116725828) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1004403881905946644) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 666607514862911496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598996) (lf 8043483056850111528976) (lf 936859778536783908) (lf 10330428900450345598996)) (node (lf 103916399599773) (lf 1135023665873649748) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 7305793433487435923464) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 10469212184) (lf 8117477213021594533930) (lf 1318945)) (node (lf 5436399685) (lf 138553095848026) (lf 5436399685) (lf 5436399685)) (node (lf 109412288176133265261412394) (lf 118760075051058) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473729) (lf 1098971775351734284) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1677860873) (lf 3391869) (lf 7674611227969055965204) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 116558702215196) (lf 7748515317645549535288) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 1099000913752653832) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 1004423677142073424) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 11677319203) (lf 882796790993436708) (lf 5570207763)) (node (lf 35737953558553) (lf 9298113868637915480104) (lf 972888583474593862) (lf 35737953558553)) (node (lf 1794139) (lf 122610043224084) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 882780298319003656) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698373275) (lf 864785696119324688) (lf 14496399396) (lf 14698373275)) (node (lf 516151) (lf 6863008546213539004462) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1098983323579875366) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 9002920909869565952008) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 1409048) (lf 891813885987192880) (lf 319523)) (node (lf 14698537163) (lf 1116998268757999680) (lf 14698537163) (lf 14698537163)) (node (lf 1958123) (lf 122610043519032) (lf 1958123) (lf 1958123)) (node (lf 3457353) (lf 936849882931986444) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 118760812396556) (lf 1138823)) (node (lf 100617059377319) (lf 14630469656) (lf 118760543928368) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1135043453861691488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 118760409694271) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 13087637528) (lf 7231952420594004721684) (lf 11476885643)) (node (lf 1071961176664227982) (lf 11544100904) (lf 936849884811231288) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 108864469516300) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114361) (lf 14967046252) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981044251920580612) (lf 1597536) (lf 7248150564) (lf 10182981044251920580612)) (node (lf 136352328261800) (lf 12483657786) (lf 1098997069891141706) (lf 136352328261800)) (node (lf 68725987057755) (lf 105015977410596) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 801715503818473480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846764701413228692) (lf 138548129792016) (lf 972885282792177702) (lf 846764701413228692)) (node (lf 565315) (lf 113262180548666) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 105015977410608) (lf 2007269) (lf 2007269)) (node (lf 3506473) (lf 891794094777597964) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 120953527566348) (lf 4630618117)) (node (lf 31338833174537) (lf 1135024762163740696) (lf 115455969345584) (lf 31338833174537)) (node (lf 53331750412305) (lf 1004400582565707784) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250681428) (lf 118760544133190) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892722831) (lf 11274838056) (lf 9002893894868871446548) (lf 13892722831)) (node (lf 133603213631667) (lf 113260972589096) (lf 972888582803505212) (lf 133603213631667)) (node (lf 9002984002601856041108) (lf 14966161420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250203) (lf 74770012012552) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175943) (lf 119859854442586) (lf 909834881834975268) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 1135009372222488634) (lf 120960775454812) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 14967046180) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 7231952413996934955016) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 8043735258429244735504) (lf 909820588183650346) (lf 1564833)) (node (lf 6912860231) (lf 13825212494) (lf 6912860231) (lf 6912860231)) (node (lf 16711999657) (lf 7248535600) (lf 16711999657) (lf 16711999657)) (node (lf 3424567) (lf 120952453365772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 1098959680723779604) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 864785696924631068) (lf 9002920932959310135346) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 1004418174752014344) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 990902975072010314) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 82209907429036952849072136) (lf 105564660326464) (lf 9002947938064399990804) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 7822284270745919422504) (lf 936856481880997956) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 891817739512496148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 7453151213295266594824) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 774711504548462608) (lf 111057922768932) (lf 1269787)) (node (lf 139101174472877) (lf 1135026964408533082) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471084095471648) (lf 882796792805621798) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 972885280778911752) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 1134992876326060056) (lf 9002956957358282653738) (lf 6509830173)) (node (lf 180325276237892) (lf 7084387493895012302902) (lf 180325276237892) (lf 180325276237892)) (node (lf 16846250155) (lf 1098983324385181746) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 114354578391052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 9002776801278559600660) (lf 92918464454791)) (node (lf 12617883818) (lf 136349911810076) (lf 9002893914660080746552) (lf 12617883818)) (node (lf 64327672045651) (lf 12818087948) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 118761350226002) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 990883183660941348) (lf 10403094675)) (node (lf 66524279136281) (lf 981877084186689576) (lf 9002947965552190685254) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 105013293449236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 945830694041714696) (lf 1007735) (lf 1007735))) (node (node (lf 51129237069845) (lf 981879286431170576) (lf 134148204101668) (lf 51129237069845)) (node (lf 1564855) (lf 9298023799943902789678) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004403883382341674) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 936823496532164616) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 113261241024536) (lf 118759604289584) (lf 1400995)) (node (lf 14698504331) (lf 9298122896727891165262) (lf 14698504331) (lf 14698504331)) (node (lf 16040943823) (lf 1099000916973879352) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 101162317971468) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 936856480001851404) (lf 286725)) (node (lf 1315106069256880132) (lf 138550008840216) (lf 990895278289027120) (lf 1315106069256880132)) (node (lf 14832722117) (lf 8043744303011894837332) (lf 14832722117) (lf 14832722117)) (node (lf 1958097) (lf 1004423675799896124) (lf 1958097) (lf 1958097))) (node (node (lf 92368171745412) (lf 878294295977984016) (lf 909808493555744788) (lf 92368171745412)) (node (lf 61026184060971) (lf 8043735265026314502172) (lf 8117459206319666413624) (lf 61026184060971)) (node (lf 64327672045637) (lf 12818186252) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 115455969452114) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 13087719478) (lf 990885382684229668) (lf 12013756563)) (node (lf 11511308769138242404392) (lf 819750801236213806) (lf 990900776921169990) (lf 11511308769138242404392)) (node (lf 138003407855819) (lf 1099000914557960212) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 747672308155727880) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 7600842263873569800208) (lf 9002812839971183280166) (lf 51131384569869)) (node (lf 96718788228421268288176160) (lf 1116988373153349678) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990851) (lf 909832139498405930) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9002956938666584981512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3178845) (lf 118761215098892) (lf 1597579)) (node (lf 6715398561535624495238) (lf 100062001020952) (lf 118760812396592) (lf 6715398561535624495238)) (node (lf 131405666967751) (lf 860268901815189512) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 107764958199876) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930122) (lf 13087014936) (lf 972878684514353172) (lf 1206980094371930122)) (node (lf 11215908654132681310224) (lf 963864889532268584) (lf 9002956965054864048184) (lf 11215908654132681310224)) (node (lf 121510599237781) (lf 115455096930316) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445854497302812229816) (lf 120953527591004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85771907383428) (lf 16912449603) (lf 882806686598234148) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 14631141466) (lf 9002956978249003581520) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 108858027065380) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 909801896485978120) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 7600923328666862616592) (lf 8117477210822571278374) (lf 270363)) (node (lf 1630403) (lf 136351925076026) (lf 1630403) (lf 1630403)) (node (lf 1958119) (lf 122608834625584) (lf 1958119) (lf 1958119)) (node (lf 3359023) (lf 990873288056143884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 81367081975828) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 774711505353768988) (lf 120953527566384) (lf 10920724715757726105608)) (node (lf 14027448465) (lf 1004410478170505224) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320661) (lf 122608834936902) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892968591) (lf 963877533915988008) (lf 891794097328144404) (lf 13892968591)) (node (lf 1089971177395601554) (lf 138549740404776) (lf 7674737355146901635140) (lf 1089971177395601554)) (node (lf 47834326425623) (lf 81370236092436) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084829) (lf 936823494652559368) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429642887) (lf 864770297587499024) (lf 107759387836452) (lf 14429642887)) (node (lf 35738222026781) (lf 105564659777600) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 7248535588) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3318163) (lf 972878683709046792) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 9150566924451595370512) (lf 972880885014036522) (lf 1826971)) (node (lf 127008023109831) (lf 14227865684) (lf 127008023109831) (lf 127008023109831)) (node (lf 136354878750888) (lf 1004403883919212594) (lf 136354878750888) (lf 136354878750888)) (node (lf 3359035) (lf 945847186716147724) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 7674593213570546450452) (lf 13355835527)) (node (lf 129205167038635) (lf 1116987276057837596) (lf 9003001997752602951730) (lf 129205167038635)) (node (lf 133605361361107) (lf 990866691188293640) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798647) (lf 1099000918181838922) (lf 7986798647) (lf 7986798647))) (node (node (lf 114358941237384) (lf 116561320181844) (lf 990910675210174484) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 7822347321140702724136) (lf 9002956971651933814852) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 1004413777510744084) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304224719037) (lf 666607518889443336) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361555) (lf 7822176171160722800656) (lf 114356457701412) (lf 10537361555)) (node (lf 1135012671898730652) (lf 102266258800686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827427) (lf 945860936248999974) (lf 827427) (lf 827427)) (node (lf 3293461) (lf 972886380290555912) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 864783491727163416) (lf 882803388063301680) (lf 6509830161)) (node (lf 1663051) (lf 7896134305132256542774) (lf 1663051) (lf 1663051)) (node (lf 200118431989860) (lf 1004411580903374904) (lf 200118431989860) (lf 200118431989860)) (node (lf 3342661) (lf 134148203610124) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 936857579513495564) (lf 286739)) (node (lf 30239724199943) (lf 1135002771930857496) (lf 936856480001851440) (lf 30239724199943)) (node (lf 14765654218) (lf 1135023662652194900) (lf 14765654218) (lf 14765654218)) (node (lf 7986913395) (lf 1004411581708681284) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 13087408144) (lf 990873288056373268) (lf 1006739467)) (node (lf 96218744414351) (lf 981870487116922908) (lf 972888582535069752) (lf 96218744414351)) (node (lf 121510599237843) (lf 105015708942348) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130805) (lf 1099000918718709842) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 13825064995) (lf 107756703318052) (lf 1220629)) (node (lf 136901614297257) (lf 954858790057574446) (lf 9002947967751213940810) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 122606955348004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 7674593206973476683784) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186389) (lf 102264245534736) (lf 7453313359374526644262) (lf 103914386186389)) (node (lf 141300197728417) (lf 113261912113206) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876069) (lf 122610043404330) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 990866692060708872) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3342685) (lf 118761349333004) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1116998268757737496) (lf 945870276460675120) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 74773166325768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 954870333855924252) (lf 972880883537641492) (lf 3154255887)) (node (lf 1466419) (lf 95668786282536) (lf 990893080339775544) (lf 1466419)) (node (lf 134705007206597) (lf 14496292876) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 134153237332076) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 113260637192270) (lf 945857082320945188) (lf 954848892909928580)) (node (lf 103916399583387) (lf 864791195556511798) (lf 990906274479308880) (lf 103916399583387)) (node (lf 12839492374438441861204) (lf 122609103093796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105597) (lf 990866690986606600) (lf 2105597) (lf 2105597))) (node (node (lf 778267) (lf 9150449830861283524624) (lf 972892979373686822) (lf 778267)) (node (lf 5704818693) (lf 117660629778496) (lf 5704818693) (lf 5704818693)) (node (lf 16040911047) (lf 115461539381296) (lf 16040911047) (lf 16040911047)) (node (lf 3326257) (lf 101158828146700) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 891794094777729044) (lf 2617319431)) (node (lf 11342766217) (lf 7895963154052764991516) (lf 9002857882564526833714) (lf 11342766217)) (node (lf 63227757764691) (lf 909832137216704520) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205973) (lf 936859779543466058) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26939175854089) (lf 95669055676462) (lf 8117477200926966628372) (lf 26939175854089)) (node (lf 31339772796967) (lf 9150404808059149271080) (lf 9002902928456405270596) (lf 31339772796967)) (node (lf 119311441748167) (lf 1004396185324437524) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889492573) (lf 74774038544392) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 31338296188949) (lf 1134986279256260624) (lf 990900775847247908) (lf 31338296188949)) (node (lf 106115557187757) (lf 1135020367338766414) (lf 106115557187757) (lf 106115557187757)) (node (lf 778327) (lf 134155384815652) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 972880882732335112) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 9298275985030361579536) (lf 8117450191423830261802) (lf 1564815)) (node (lf 1035941177349128326) (lf 138552827412566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 936846585403932722) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 936842186350477324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 747678909252026388) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 102265050841116) (lf 7305793459875714990136) (lf 8633913991695816810658)) (node (lf 8929206034056162730178) (lf 122604674187272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 118761215221840) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 13087637600) (lf 1098959680724369428) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9150512894450206359592) (lf 990899677409542212) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 1004418175557320724) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153060609606975676) (lf 74770012209160) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 783720902826508304) (lf 115455969345572) (lf 12550627475)) (node (lf 1564735) (lf 11677728814) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 990896932522786854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 972888579313844232) (lf 3424537) (lf 3424537))) (node (node (lf 12953329809) (lf 1116985074618007576) (lf 1098976173398310960) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 927843784262795322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 945860937456959544) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 846777889042399244) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1098987168514752524) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 13825064984) (lf 107759387836464) (lf 88859811120685952419553314)) (node (lf 44535523139655) (lf 1117012562409160794) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896947) (lf 936856481008582724) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033287691) (lf 107212048171024) (lf 972875385979420692) (lf 5033287691)) (node (lf 855780147877691534) (lf 1134992876326617116) (lf 7748569360841078079544) (lf 855780147877691534)) (node (lf 121510330785989) (lf 107764957872140) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018101) (lf 14496399423) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182728842672787832836) (lf 14362894422) (lf 115454224236580) (lf 10182728842672787832836)) (node (lf 136352328261814) (lf 1116988376643207214) (lf 9002956974950468698186) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 122607492284452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 6789167505832317108232) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 117657408552976) (lf 972880884745601062) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 136351656640566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 1099000916034355242) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 81367081844748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 120960775323660) (lf 4630585349)) (node (lf 22542605918217) (lf 1135020364117164056) (lf 1098992666072973360) (lf 22542605918217)) (node (lf 1712209) (lf 1004396184519131144) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 945864779774967878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 107213927809064) (lf 7748515297854340235284) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 100066832859176) (lf 8117450201319434911804) (lf 11289920813158002606098)) (node (lf 9003002018649834406084) (lf 122610311200780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980598971) (lf 74769206706184) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 1135023667417153620) (lf 1098979471933243428) (lf 1677910023)) (node (lf 138001260109995) (lf 1116992774689718326) (lf 118761349546066) (lf 138001260109995)) (node (lf 14832853205) (lf 122609640030244) (lf 14832853205) (lf 14832853205)) (node (lf 2105537) (lf 972875385174114312) (lf 2105537) (lf 2105537))) (node (node (lf 1319067) (lf 9150512881256066826256) (lf 1098997067475222566) (lf 1319067)) (node (lf 1026937276495052932) (lf 138551351017536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 120952655151152) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 114354578292748) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 118757188206612) (lf 2617434119)) (node (lf 32438747488267) (lf 783720903631814684) (lf 9002893911361545863218) (lf 32438747488267)) (node (lf 102158438020456222141603906) (lf 936823495659749384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 118760812568650) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 44533509398541) (lf 100067102187574) (lf 972891878654083092) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 837761896110571560) (lf 9002920942854914785348) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 882810540257738772) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 6789068426640514777096) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428896601853558792) (lf 702640713149677584) (lf 945866977925742628) (lf 10330428896601853558792)) (node (lf 139100906021037) (lf 981902378054402134) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7453367386077380771848) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 864776894657298456) (lf 9002920928561263624234) (lf 2214830105)) (node (lf 4765294601) (lf 16643981408) (lf 4765294601) (lf 4765294601)) (node (lf 16040943819) (lf 122610043469874) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 101158828245004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751602697) (lf 3416479) (lf 972870987932844052) (lf 2751602697)) (node (lf 12617883818) (lf 117658213859356) (lf 972885284000137272) (lf 12617883818)) (node (lf 8929206034056095482002) (lf 105013292728332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 114356457824336) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 11678277678) (lf 909818389160312868) (lf 5570453523)) (node (lf 66524816023607) (lf 8043744278822639026216) (lf 8117477228414757322822) (lf 66524816023607)) (node (lf 51133398278219) (lf 990873288258060308) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 891787497707962376) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618171440365453450) (lf 927836090902626320) (lf 134154915053604) (lf 8043618171440365453450)) (node (lf 516143) (lf 7084369475098456277038) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1098969576328912934) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 7748569334452799012872) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 100067101294616) (lf 909828284765110320) (lf 352291)) (node (lf 15772278987) (lf 1135012667535917120) (lf 15772278987) (lf 15772278987)) (node (lf 1958119) (lf 105015709368376) (lf 1958119) (lf 1958119)) (node (lf 3539273) (lf 945857082320945164) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 990902974870536204) (lf 1204359)) (node (lf 96218610196615) (lf 786456) (lf 990900775847247920) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 12818571276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 118760409915460) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 107214061027352) (lf 7305739396888977145876) (lf 13624500363)) (node (lf 35737416622121) (lf 819749701456150568) (lf 9002947957855609290808) (lf 35737416622121)) (node (lf 117112149942421) (lf 111063492804620) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641107641) (lf 134154915668084) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981046450943836164) (lf 16643981347) (lf 134148203610148) (lf 10182981046450943836164)) (node (lf 1531963) (lf 12886310976) (lf 9003002010946742485066) (lf 1531963)) (node (lf 53332555816989) (lf 107764957872164) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 828737101985349640) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084564) (lf 7084369458605781860368) (lf 8117450189224807006246) (lf 990879889489084564)) (node (lf 581699) (lf 116560715481146) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 107764957872176) (lf 1876165) (lf 1876165)) (node (lf 3162411) (lf 909808493555515404) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 1098999263142838284) (lf 2483200005)) (node (lf 31339370061861) (lf 119853210615832) (lf 1098993765584617520) (lf 31339370061861)) (node (lf 6510223377) (lf 860288693024784392) (lf 6510223377) (lf 6510223377)) (node (lf 13724918087124272316500) (lf 122610043633734) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 13087604776) (lf 7674737328758622568468) (lf 11745222795)) (node (lf 133602945163411) (lf 116559507521576) (lf 972891881338437692) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 134153237331980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 828737101985054728) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 756683904919994384) (lf 936856480001851428) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 927847087897952320) (lf 1098999269853921372) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 120959097602084) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 7305739390291907379208) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 954842292282884112) (lf 945849385739485226) (lf 1826977)) (node (lf 6912925767) (lf 136353267253326) (lf 6912925767) (lf 6912925767)) (node (lf 2040037) (lf 14966161456) (lf 2040037) (lf 2040037)) (node (lf 3506487) (lf 7248052236) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 747678905225494548) (lf 10134560903)) (node (lf 102816082665643) (lf 927836091707932700) (lf 9002947954557074407474) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 118760074706952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 1004423676739420234) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 107215270019136) (lf 972892978165727252) (lf 114908697059465)) (node (lf 101717107859607) (lf 7896071247040891846696) (lf 9002947964452679057476) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 891794096455729172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 7674512142180183867400) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 92368640737296) (lf 1098989367538040868) (lf 3959660571)) (node (lf 139101174472861) (lf 136350985551968) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450596896) (lf 1004410480183771174) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3391763) (lf 8117450172732132589576) (lf 3391763) (lf 3391763))) (node (node (lf 2214797329) (lf 94569274605592) (lf 990910676686569514) (lf 2214797329)) (node (lf 1477224662940811272) (lf 7822284278442500816950) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 115454224236556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 828743699055116308) (lf 92918464454789)) (node (lf 12617883818) (lf 138548935098396) (lf 7453376419664914595896) (lf 12617883818)) (node (lf 51132995624981) (lf 6375637004) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 118761349439570) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 927848737299611694) (lf 93461709930532) (lf 12013707411)) (node (lf 35737953443865) (lf 1116985074618466344) (lf 972892981521170502) (lf 35737953443865)) (node (lf 121510733439179) (lf 81371108990996) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 118756382900232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069837) (lf 94567664451600) (lf 828753594659766310) (lf 51129237069837)) (node (lf 1564847) (lf 927837187193028654) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 860290894329774122) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 9002947931467330224136) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 117659287601176) (lf 990893079265738800) (lf 1466531)) (node (lf 129207314800843) (lf 981897974907617358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 936852082962071612) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 1098979471933243404) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p36826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7e0fd82dea8f7167432a540581e60adca02811ea8f303ac032822aa8ef0554a3ac8370edf21a43b75473820204ba3bfc77f036951c62be86548f3321a43cc47bd90d21ef2a37d46f0c7d0cee12f833aa8df1f9442f546d83da0e5aa35c76710bd0a5638e829503a551a603685b707a5519e06180bf005951962bf80230455518e2a5872b0ab5481e847920703023f8aa2ec72b0a52045456493ed28b95186a308485090242e2a30d0df091a4b82239c3ab08e5517e1bf80bb270151760ed834702be0622a2dc83f03121dee3ed877aa87750ec8a0904d08fe45122afc54b0abd0ede02383b6a8b316b42e34f518bee17d42c64ed9906e219e43488669593152c0ee85290ab528965128ac913ce0bdc4f24ac986060bf45644a25860a0bec1808a249d833b0476c8185030e3ad276ccee503023b32760ced91d82060c7a85457808a0202514c7030e161bb2239c62b08e527be51489eea8ab1cbc37754539a0e3a3c2418e30a8a348648498483247d11ce085847297c71cbc9ec94410b192b8e1d485df0b192b3e2bf802304590cfe1bd833e945f01840404a2994520bfc17a8ace94532b8c17c8be293df28a44f782f3145d513e0808474a89b006c0118080a897007c0405449a2d611ec8a154478aaa13b2a22c0610459510e2a9855508dd51062da85b10e390ade0fc82b6a87f0eac0808472a87b1adc19f543ba876415423d9058a8771224241916ca7b31cbc9ec5439875611ca3a6c8310e9950de0228086a86b0bb40a28086a8670e9c2d583cea86307ec2d6822886830dec1a0542f8bbe027c139542d83d603a214ec37f053950ae1bc81ed072150a614c86038c0617fc2c6542783ee024c12e5425880210942095423a8463c7c0698fd6a847035c06c8ebea8435084a118b8d06062e5aa11c2f505fa2ed2a10ca2114220bdc50a541f807a506aa0ec1f701320972a0dc59307611e7e2c985d1073a07dc049803d04ba1e7c1d847e590621f92a0cc0f5007e12149cf9417a72e04723b3c8310ecd5056182863ea7a31bac25286569f230e740c193a327a21f9c3b4c7cf0ed13e0e7c1848b08fe3e1a7c1cf83090a3e42a09c57b0afa1b0a9a9c5b726a5504605d80e8a81f0d7c3988396a81b1c941c2540b83de0e5aa04c09327814dc62c89370a80f4dd43c3540581da1d82a01c6b10e5a1c72a00c6950d461c723d8c09904b503b643887b081cf03b40dd80e6a7ff02f407253fda7fa16642ca92f2a7fb451c2c89148a1eb090411d90f4a7f7443c11b9180a7f34fe496e859726654fe62c8859325bd4fde085847685ab0dd416a53df86e24f7a9fac3a700ce031c1e953f385b24d4a9f8c02d26ae0afc17547a790fa1e9a9f7c1bd039e03929f6c8350eeb21dc3ba46b18d661ac42c653eba22a460c11b8f28845707ec115535383f64d4a1ccc3790e6a0c341cc53e986f20e629f3c16109f910c62ab80c708614f9635c84670a254f8e3eb883b907a20ea9f0c35d0ddd4f7e0f48388a7bb1abc0b28324a7b70dec35f93d98bea1c729ebc55306f61b0438e53d58c56042c16353d3817606960f780e28347068c0db81a4a77b15bc9de85eaa7a31234079811e8e931e244398748a79f17ec305473b8b3e49dc2ce92ab0e763fe29e6c6b70e394f2e39786eca79317a49e3c84f0f154f1640e887d0ed54f0e36985eaa78300c406980a4a77f15bc9dec84d10e221029ddc6d3091619029dcc0cb01054ede12a827aa76b07cc01d8206a767173c2f353b18ba2179a9d5c6d50bd14a863f0884f90c6213a3fcc17902511e7e9d5879e8e8f21342f347438e862174320473ba26200ec95681f30b1e081c1ce858f0aee15d43c3878f0e761d1c3fc87e507624e8c23c84870902429c95492a1020211d427a84ff251e02542e783f0a75f19ec0a482eaa75b1fe49d5c8710fb94ea67a380d123f94e9e0c180a8a74b007400a8082a747165c020848d07614e8624280f5023d4e7e2cc8206a73b19ec0a484e0a73707740da855b0efa21f44195399823e4e5e3c6876590ae1d929cac7f910e21d3a9c9c68f0d2e1c729c8c18301554e3e09d8663271b05649c5c68b27131dc441e886ca70f110c9c2c5f90c154e0e0dd81b9053a1c4c17653818bf60a729bfc3750272199416b868b02631eec43e886482571ad4289408b8262005c09540898116004c04445ed8d261a8438e42df8b5a093416f8069045917a62f685630bd14df607d8126a6f7173c2f540fb81fa03ec0e944318c0a10c214dc37f05351bde2ab860508691bd637a87010ded4d360ff934ca6f3155c21847ed90621fb29b3d3670f3d4dde43887f88fd31cec3f4537590e21e7a9b9c0070006174412d53718daa17aa40bc743102d1ed63a187b4a6df1fec43188148f2b1e5443987b2a6db1ffc3d2536b8bd64da63fc936790e221329b2c8730f290a5e1bf82968fff1d1c3ff53638f2a21cc3d0536189564d7a3c9c8710f254d7e1d283b6a6bb040424a812ea6b720e43adc8590eb54d660a1814700594d5e0a2814100590e5e1bc8396a6ab02bc15180dca6a701b411653518aa6110c1fa8430a69f0d440f68396870f0dc41c3465d80fa01fc01646578cba15d432b534d81fe1884163534b8376070c0d0420583e608129a4d347269200c401a8f94a6934d1c769803b1d694d1e0198039007e3ada9a2c1e90709) (ReplayFast.packedGroup 6 0x50b2056d48b06da0d9c5eb94d7068a2f5c5da81e9158a52641c387d10f4e1f4c3cc843701ce01c4a6c870304f6095412f832916e202b407481b914420c7417f82eb27e20922056c0ad017a0a2c2f98bbea9b3182c9e793870bde2dc45df827b016a0954145548ba936522aa69c51929b1522ea698bd717b61c8c53e81dd0a561574a458b2aa9b7018411554d98d561c8c29e8bd302ca0c9c3e5883b28fd534e5eb94d329af10fc4cd54d3a9a62f5c0f794d5a96610e45df54d3886e2f5c5ed87230892266c0f38b2b06b629f429594b4a97f2ed4a5f8ac4a9a316b411554cf869e03a442c93cf016e533613d94cb8bea09d23b6c76d02a553260b08525298f1aa427e54c58b2a530ea3494c1a78e17aaa5fca21063a0bfc8fc54bd83d652caa5dc3f5086152e60ba86c10a2952de08a8188a96b522c2ae54b3817a03a2a58c36116550e1e3958386a95f194437654a5887a5292a56c0bb292952ae395838727c615729a8c0bd26a152a6224860b0e1a17dc37694a78b3a171aa4ec1dd293a523c2ac54a5a70e2efaa4ec1dd068a20d441f87750fb252745da8353174e057c0c481150a7e2f22a4ec72b2939528e15294a1976a0d74595476d8eea1db23b8c7710fad527e1dd83e2a93b0bfc3ed549b86b62caaa4cc2a5053e266c5b894978176097ca4ac5fb0535524e302829aa9231574a47c437291d0a362f9828ca91f10e49c28bbea91b167c2d585c6a91720cc3e38345069e2e9c0af86ab276e0c9aa44c8170fc5521e092819ea90b212c41a54838fca1e02a1ac4a7011550a63a28832a84b07b49f4541b80ba017c0e9541980221e02a06c1b5108d4fee2fc84328103007404053f184162e5a9f3c6a910ad4f6605880dca7872e5c1058b70a777443c2cb911ea73f1c8c9cdc52b28fd4e462409082a70717ec14c47cd8f9a20fa9bfc10b0c560b229aac013003e04ba9a2c6db0b221b725f1c1fb17c50a561bf8294a1eb0ea4a124f9186fa4fc2512c54b273527be1be943491070dfca144881a1ea4fea2adc7270ab521fe01c939090fb16449dd487b8b224f0a43bc2fd26fd0cee1bd833a90eb1acc9ec4873944a27ba438c371281921a60f9941890c70e74a0d485d80823e423d8c5d30f61216639b860a90af15349f3483d837a4e0a418c03f273d0ace0fc82b2840307cc100438986e20e22145c377051509760fb825c84b707dc12d43f387420fca412c1e526a915762a5855c85af0dd416b421b83ea086a10bc1f5042d08660fa8218851b0ddc14643ef87420fba169c37505a50c8e1b98322840707cc101420783e6081a15cc1f905710ad60fc82b48fb70dc49a2438586e20e121d8c39d0761116e1d1845a878b0e7c1e244578746115a22fc3a308bd11661d1845889fb153427e441d8aa2107227cc54d09f11df63ed877c8fb31f6c3ec47cd8fb61f323e0c7db0f8106d641e81b48ef320f43bc4809907a20223e7c83d10491d7641e875c8ee320f43b847af8f9e1eba3c8c7cf0f211d663e787588f731f3c3dc401190620042416c8311059203e418880e8eaf20c43ab4819906220622eac8590ba9201e42c88068feb21643fa479b90b21e6a40fc869103d1fce43487f281f321dc07c484b90ee21d2411c87710451f2643b87c8908721f4421474590fa1d12410c87d1041207643e881c900721f440147c790fa1f1a3ddc87d0f75212642b885c9057215c41547c590ae1f12414c86310511fee43187fa8f5b218c3d6475390c61d4a405c87310151f0e43987c28f5721cc3d5478590e21e1239cc8710e71204643888108dff220437f484791061bfa422c87f0dfd210e43d86fe8bab212c2ea456f908a15ba420c8430add1e16420856e8f0721242b74781908e15ba0dac78303691df63c281b48ebf1e040da47458efa06d207cc75f01f100463a280108e831d04008473f8e7e004239ec73d00211ce639c8010a90307cc2c88206864b0dcc192432786e60c9a27dc54d09f5132e2a784ca8993153c26444cd8a9e1332210c5510841107e2a8841e87db0e841f643f187420fc21f5c3a107d511761d1845ca8ff152c2ad45598a961562a31c1e928c50ede1d283b68257154c095544583f65112571c1fd15c550f61bd943ca89f0eaca2753f38b6e4fca9efc72b27bd50762e9941ca8fb07bca0853f78c564fda9d1c39d274551a62ca93b4a7bb0dcc9ee53e58aa64f929c0c37f27014d862cf936085330dfc14c44358aae10d2136c1fd04d909c60fe827084df07f4137450f8aa6143a200c3a9080110be2ab842e885b155c21644338aae10ca174c37d05d10bb61be82ec85df0df4177446f875611ba1a1c37b06850cf61bd833c845b07ec116422983f608a2117c1fb045d09ce0fe8272858707fc16142c783fe0b1a23bc3ab08ed11c61d58470844f07ec11343d1874e0f42272c55509c9138e2aa84e289c3155427042e786fa0b9a175c37d05d54d3e1bd934e859707fc16542c583fe0b12164c1ff059109d60fe827487a70e9c1e943cf874e0f3a1e5c3a707950f361d383cc88eb0eac23a44dd8aaa137226fc55509bd0e4e1bc8392872b0de41ca439186f20e429a8c5f926a1145e2a985168a27154c28945118aa6144228ac5530a29510e1d39468a85f0eaca214acf83fa50ba2c5c58b159d503e0f6940ea73b15549ce53d583fe4f529d7c37d275d)) (q (ReplayFast.packedGroup 6 0x55160f18075087e2f5aaa1c0b7017200b2aa0c15f0d560c92a9fc67905dd54f6391851d0ab954ee3959534aa73076441988390e8a1d6c0bd80daaa6f0d6c1cb553583ce10fc2af55338cd204fc16b553183de54ae188952aaa5f14ac0c544cb8276198c265552d8f221e0aa95c73527d11f062af95270f8220faa94c5250a46303aa8fc2fd2a3d549e17e81390cca0b5a5aec185030e3e92531ca6316ba147c5344a638a3a14ac5315525829213924eec51d13b9548e0f18158aa4304e409d8b32aa3f04e4a8b4109821204140e9551d808e021aa8dc46109b9546600a801d010d545e39385ff83c617faa8ac52507e1544e12685c6aa230dec0b581d2aa1f05ac1a0550d8e6e4e1aa85c16d07f61452a84c541076a104aa83c7010c152f6e03a8bdaa90f1504a4381670059541630280c70865537e09f94deaa07272c21d8c02936f10fc21c89b6aa030d8414054ff8c421962a7ec0c3044a0a72a14c54b027650a42af54f3a9e605c416154fb809e086aa70c60529c153e60e482eea9ef01d40ac54f3a7aa53cc16254f58bba09ca36ec6a90db952d6a5a8188a9e718a428954f1808a020aa77c41d100f201c41c54ed8a82059e0b38123033d53ae29381e30db553a607f82c2a90b052427146dba8fe521436d54e7876a012a910cf3107ae4882a72d4670539538e1d583a90a215386063829ca9bf19a416a54dd88622b3ca4954d9808a020ca6bc01f024d533e1fa94cea96352c40ac47c38f862012a69c13f0cd25032a67c7010e0a52fe28a81c326f1529618593e90e061c14a52477b8ef6062aa5ac7790f9552c63b7875ea957098414d54a986e61f1c3a2832502660abc17554a5843a0a740e482eca94716dc03683d08ec70d3c3b15493818e524aa50c7590fcd1e9600887a4a93b0114a48c59d2921526e022941b0059526639786f297a7077408a8bd31591524625a935ea91f03fc096548b84e202dc074487984e209b42ef88789047208c41a491f8e5e4f3a3b1c91f04be0e5c0db81bb0ec5504640e88330abd1ed639b940a8e831ed43a0432782be0c9a0b4c16702d200b29ecc49509e50c9e1a5832697b704e40ac4bd78abe2f4ea3a815a97931d6442a4bb58ce61c725d3c5f308391896312871c972f07b45b8c737072d2cae01e80a894fb018c0414a218bba09d24cdc7390f0e081a492c7f307c5248e0ec89210be30d2c2f849218a561c8c2ae40ad815a0a04595491f84be1c04382834103862b123b1cac50e1a0d02193c6ab064d02b648f8bb50ec628840f080ad165503c62d0935e815b02b407881eb01d202dca08834506c20d545ed8ba717ae09ec12a827529a6177c207491fa93603c23b1c449015b2f5ca6b80ac870f0f94132c7f5107102b64cd8bd7070e1d8c5da8b2b05462dc40f385fb176a1cac0568345124a24842af883f0fb21f6c1789421043a247c14c86790cea098c132491f843a0bb40e49380870f1d8c5da872b03ce0e1a3b1c0f1015a0d7c39b81ed27d22f6c178830b14421c8c3b147c3903e13323b1cb9702721d760f380750bff157ca3a815884cb17042c6413d852e0a742ff827281e32cac5eb80f1133609941ae8bb506ae29f43978ba70892182c9e785f5144209eca2e82751792027c29f840e81e32f5c132872f294a09943978357174e0d745da8a7d015a249449093d905462dc42fd85c10b761ac4078851f0eba2f4c2c683fb04c61782078c2a316e20dfc395854b14fa057c0ed837104ca02b411883451246247c2ae8837106620d441f87f310421dd43ec818903161f6c01c80a1019a03443be814d01e2522c376948f08f204743b087630e721f0c09e8308a91f196430d871d288e3a52a45c53b0a7e2f4c5e483e50d5e120c27d53d984ca0d745da872b14fa076c1c3c345268a0e1a3b8c3850ee205629e1d35705d94d163eb883b0abd2efe05a841e84cb0994595466780e2039a160c6c10a2d099653e8bdb17ae14ac0ee82c10cce0d9c2248bb5015a0d14492892101ce01fc127825104f609941949463107e1f64438942126ae0b9a333c6670e6e07bca6746678a561c8c0ee843729690b0653e8bdb17ae14ac0ee899b0cce0d9c5da8723015a0d1421f855d295620fc15187d916e221c42fd825f05820a62425c3bb0cd204fc26646678a561c8c0ee83451246247c39b834f174e52442f8c6ab02be0dcc295872303ba152c41988350f8e1dd44258327064a06240c586dd0db64d1404985d10c2a03cc2f3884d26ea03b43c2825b056e199c2f8884285830874a10416f8d7605ba075c0b901d505be0b782c106852b1612f829a90f305d428a477b8ef621e23d3c1650d5e0c9a056c0ad0f4e52c453e47a7815a1cbc5eb8ac5124a24843d385190a52147c5e48bd30aa61ad43ae94af1ea2182c22494590b8e266c2d494a30e3a0dfc1be93c31aa11e9e5eb81dd015a1e9c1a28bbf295652825dfc0ad0e5e2f5c56294a3133652a4a4e8a208f4f02b4397948f17ad1d7628c85290dda19245e440ada93202b45eb948b176a07a456283450f4e0e1c3eb875d29b2266ca5f8443177e01dc9ec54d9958a2ed43d38449297d1e9e15287a70892266aa4cc0ad17ae522c5da81e917b62b141a28a7d06da0d9c2959499295553560b284fc815b2f5c05694d7086e07aca6a53f184ea09ea3d3c29f054a2dc44cd828b8176) (q (ReplayFast.packedGroup 6 0xdfca18824f1892309c1188c4f0409309e01f95ad184d313e6278b6506fa0dfca18824d049e317c6384cd78b3a12a49af4c71aba630fa62fc78f0e9a313c6248b6506fa0dfc2d6822f009a50c411895a52b5a315462f83d719ba0544ae64c5f96ca3124627878f0e9a31541be837f286256b42d6822f009a004c1188c591b3e335c0a8807b01a2325a62cc7670b3e4d7c62f84791d3e33c424e815118b239f262fc479095212446818e8b02a2316607a811c98ab0df41bf94310b5a08bc009824d1bf616746f28de126be12a46f94c4f98920df45b2837f286208c462795ad040a3124627878f0fca317c3c6884906fa2d941bf9431049a31646f0859f06fa2d941bf9431049a16b4117801326be37cc23c8c5498bf2d94ad293a307ae337262cc78d10923164ae88c4e98b32d941be837f0b5a08bc009859f26be11e4317837d16ca0dfca18824d0e121c5c1bc8c550d4e508262ac59f06fa2d941bf81cb0b5a08bc00f80132b4a0dec38b935f09221394278867f0c7e18341658dd0989f31245b2837d06fe16b41178013286208c41278c27007e08143c3878f0f1a20443b387e510924e8c621859f18be4d7c23c849109463164632861301ea4e84320852508b931261be8b6506fe50c4118824f2b4a31c4aea85991c76576c6218c491c9208143c7878b0fca213c1d883d5090e3154632840518d64ecc62755db98e257542cc837d16ca0dfca188231006a0814aea80351c7631c42cc8b6506fa0dfc2d6822f003e004c3c787e52ba2576c1d855d18f1e1d5c01a8d9f192e0344ae880a4a6c31b4c9bd4e3b96ca0df41bf85ad045e004c9b08e3b18bf0df45b2837f2862093c62f4e3b9c76575401a837d16ca0dfc63885ad045e004c9b0840908063a4474c8e551cdb1b4cad04e3b96ca0df41bf85ad045e004c9b095a51c760f6473655dd86f25082aeacb6506fa0dfc2d6822f002650c412795a51a4a575468f93611a7131c61be8b6506fe16b4117801318e24d8474f801f002612d40964c7198e22d941be837f0b5a08bc00f8013286208c41278d1f1886367c01a82010f1e1d5c621812702f2325c06895d1014d31c66388b649c93010c01b8c2c98e30df41bf85ad045e007c0099431049e3924638812d095a317aaecc69b09e53926ad295d907ae3922aedc479025957661be837f0b5a08bc00f80132b4a0f5c71d84ad0259574e1be837918be574c638558d8b3a1bacac655d786fa0dfca18824f2b4a3494aeac3d71859574e34d94209a6703cc07a8d152b1234caae8c093012a3604ad98e10ab9f34440688c7cab9b01ec1eb8da501a232726f2c37d06fe50c4126824f187e56941eb8de4ab970bf41818b2eab9325c4ae3cb0505462c7aae2ca9b05462a82ae1c19b0251570607b8738ab7f4e240aa55bd8fc61854addc8490c7d5566aac8ab6ab73160c32a4e2d8026007c0964dc986f60df4716957d1b9156de04980a4ab6b15ec11755b386f60dfcad8c5df013e09d2ad7d55f10f9374630a86131baa12446e855ad806a00cc66255ab8e721e1c10255a98c26116aad3c551016a06d24a2c94505ee251aad2c37d06fe568e2db806d045d56862ca82072b3f4f1c9bd559d8f16213c2f3559b812a5642accc4cf2b2f018c1e845d38132174c1f85595812a02a2ac9c7e5076156463c7958f8eae02a2ac6c69b2b17187c329558986f60df4085862b0595561e0249360ab0b0804ac1d573014956062ca85e6966f2d2417a8b368f6f18540799581056e1edc076876710b65056a0a811cab030be417d957f823a51ac31f4d09889203a25b2cb651a1155f631082c4aaf70d1c5d4557990f62f240545577812602a2abac0250259509e19085d1284d55ce3a9878aa9230124a48557186fa0de434f8316aad755ac102556f86fa0de418b4d6b8b3e4d7a5b2cb651ad60df41bc95618d4a0c5a9f7c61f1aeb167432c4c83808a320a6b7c1811acf29c4537834914fd358e01f811d272e08126adc4cf287d35662678d558b560f42665c61901ee116a5b2cd5906fa0de4a108b650d3635aa641c1010259287650e851d144530ce2d084a9076d2d961be83791ab2508438487171aea1a9c6198ccb16ca00bc02193611ab52d966ac8d7506fa0de4a108c3319962d94ab08d550c2a166433f8231040a1e34424863f08f2320caae80451ab604b424081011acd320e1298b6498670df41bc942116ca55846aa86150b3219fc118803f040a1e34424863f08f212342458d5b1ade55746198c83081205446b193ef01a6250aab0cb6504620dec1be8379058a4f54a7486211ace332c6ba8485007e1664102878d1092558433f831728423562ab6c2072ad718fcaafc8490f192d961be955f06f22e3455b837f16c955a6362817906cd559e25a8d5180924d7a5b2cd5116c9557e1be83790626557aab2c5a1076d558e30a863eaac30dec1be82c50c1a188431f8d74aabf0de4aac8d58aabb167c1db555b8c3e513aaacd55905e60be450a555993c60bd455d4d51853e35429fdc44727f5555e1b986ab108555560dd81c30339554e3dd87d0aaa315f41e7954caa9f07f40fd8298aa9b11b427246258c521892a55c02d28ce52aaaa5c03f0401088614d829d04c608842c655498382145a5d3c0b5174d53be0f380b129de157a360c1750d82144aaa3c72d0c9a1a9a36dc7230db5) (ReplayFast.packedGroup 6 0x1fb63f6878eacb711fc74047ff8aaa155c3ff56598d3e58cab2bc01326bd5956242863eaca7557c1025651807e0472b27c47909d559362aa8557189a510c61a564b80c25472b24c2d90589591e67793f719a559160cd808aac871264afe46398da618e2b20c2850f2d58fe07f8126ac7b129cb04563b8c261e12b1cc1790d8a151ab1bc19b0aa612cc26355fb893657ea3ffcd0b288634a222ac73908aa1e123c0c01726bd003e27b83a1189e1ff43ff88170f02003c22e424b808a092cb0155ff8aaa154caff563580c650dab19c55509e158c66b894431c8558be23d96091c4158b627b95acac571884b14c0ff05913a2e3108e8aa94355dca508862908b219c4224a3f8c2628fc9d056278da6270ab12c1e30e4e51fcb11ced90d15588624a95faac3f1854320561d8aaa57e431f561ba75a218ab0cc5cf102a205c3fd87e307e2000c43156178b9e13dc1f55615893a57f2b09c5550aae57dab08c7430fc5583e24f95fa981f12441db4a8b8aa62a2c606851f181d58362a985572c17027c2ef8400898f1bac2a344c58c420b2220dc4c7098a106c20c940c9bc337843f356098aaa13aab03c5550aa64fdaa35c5550aa6155c1e583cd0af600742004a4585de0c5a520c049095604b251fd46b0c8127664ec8a45147e14ac5204a458a3e14945224753a7ee12fa39fc7530e7d58160d4855eac0701840435601850a0862affc10108ed57ee2aa85532bf557f630f942eabf7040423853f787564fdaafcc67f09e157de03183ccabeb1f4caf9c8670d152a1e545851d150d2f7e2e789dd8b262f7a2adc54b0a4e18dc2ad8ed90d0d27664ec89dd13b557c624e83b6a79b1cbc9e655ef80b608626fdc5ad1bf557b62b6845cabd751a4af4c5cf2b39579e08f87650ea957969cc9468abc7184c43e55e1a6ee1d1aaefc79128d1576e35a850eab9b06049cc8206ab57034c05555a58d8a17a2a92c0d1282f025405253d189e63b0c399871c9d8713cc33784ea9d170ca416443ef812a173c1f74dfb85b208b239ec21b26ca1cf26f0c769023934ce22d863f098619fc2774cb3a82e51a2652c67b2a49327604a85cf26d60fba62cc03b006a3b0a12bc0f70572095c103479784320aac3d68796841f083c6444b6da9120ec212ec2330409083e5b6825d192615ac659859b00861d2c62c8c27041e329430f8cad2ae2356c6478c9d059e08d42d2805b040a086c65fd3650f11083e23d80f7041d31666598711038a0f9c28a955b194a11ec6f0456b86f60de40cd95cc84bb32fc021859b040e1e1c9ba80ed0f1e1f9462c825d184e4ddc3c9874b191e0b3c11a8dfb056e15b42b5860d0c32086c65280091a6537ee3a5800d001603dc10d8ca50ad2187c699d44f09ea0fc212ec74b064209741678c8f197f55c46564c9f89fe513a12ec2b5056615b4006825c990b1e3c3f28c778086166c1d84c5988f20ec25c8c2851b61085e63e8c97042e2db62cd804308f23a2a10bc217192d0fce2cc8615040a0adc12bc0ed0f0d085ead28c7d012e1d2c021859b191231dc0798217190a095c64782cf046a08143c3879301da0adc2b5860d0c32086c652804d00b63274656837b06fe133c1e894390af6009413a425784ae12242468cb3195a32fc3758dfa84af166c021874b18b234cc102421781e6085c107c74b06f60df41bf8b91173e083c5b6421781e6166c0218483091212346528cb3195a32fc30f8217191e1a7c9e842178e960b3c11a82050f0e1e4c0769377056e0acc2b6856b042e086c12b804d00b6327426783cd08de105427a84ff07e6327a107c2570b36010c1ce81f50416083cad555ad81ee56b2aebc59b0086081aaeac59b2ba7010c74555d18fce573e3c88206ab9b1bac1b355ad8c321172ad2d5a51925569ead38846ab4b06f40e2819d2b4956663a581f506f60dfcacc55a58502564aaccc211041e1e0c39c85c9011a09d2ac9c37b06f22c7458f834714b13a2e62c82069c9317442f54e3b86922c7a6fdc69f0cad379642488508f731ee43c14b3d869a2cf26f0c4f717893746ac9885e998b33142468d4a9b9313dc22e4c1f8b56566204bc09718f92f763c9821889fb18fca35811e812f0abc04b859b0b32372204bc4fd192e31c463b9589194a120c07a8c1f00860dec1be83790c26374410280970f1e1e343b38849023a047c31f864103ae2f726e8c74b1a6708cc6434cdd808631aa5efc3b12542179a5eec2fd06062f7c1a58bdc97bf18bcac482af06f60df41bc82fd06062f745ef815f097e14640c587730f8e0c94aa086110c8113f627e8cbe812f025c10247cf84a20df41bc86a5063513f61bd837d2af9025e309848501ea0e8c3a581f506de1e1c3c7878d10221d9c424845b08ba4e8408e863f0c82198c09d86a90a4a05840eb87210d164e3c436804f0f9e06d439c809709f931c61bd837d29d131ae62c820498bf120c1d84c59ab261e3a62ac5d110f5313e04a84f707e13126ace8202984f3214ad98c9e96cb1d3c9bb83ee8e972d941be837f286216b4127824d046208bc009804d1892309c6168d19198a56b40a88d33189e1d2c3b2811d18aa575c68f4c5588f235aa627d5cf00f5309e6248b6506fa0dfca188231049e309c1008b6518920df41bf9431189e166462a85950b36093c61385ad045e004c3c78c6b18b2389a627c37d16ca)))) (q (q (ReplayFast.packedGroup 6 0x5e2abd9cb4705462c52bd8c73f01515ebe2e097a0ab7f56fc34354a982be1aaca5457ad83c65ea441b88670e4e0bc418596e913195eae3329556af531c9c2af5781af0202b2bd3d4770ab15e962fd8b04ab8b5714bd28975053e25babd2c95d2b8b571415282a116155e8e0a482eeaf4317ecbce579f92820a844f9579d92e22a741508b04af372964bccc11516455e5e5af82fd16694fb69f6947e86570cac0e957958e46149ca3f5793aa4617fc3b586f910391f0e3e1841eaf2304e4bc1568183d65a02bc5c13b2f164f140ac578f8a560d349f1578b82765e2a16ac13905a95e3615782d48f831c9c3e0578b8776133633184cc8f83078c3e0578984a25bd2bc3c04307615e1633282fd0d155e0e39585fea71b199409c938caf03547c58d577f8b3a167c7b1577d89e61184278577b898613c2bbcc5a507895dde0a482ecaeeb1dbc5ed5773894e5912bb8c04304092f765ee8786aedf5adcbb6c01f01055dae31b868caed30b3418b5767a7d207b41b557658e1a1c141ac86f2a6e717442f3884d10aa4dd43c8937304095d8e0f3855f01b74d6c06d55ef8b4a57ba3ddd2731e860f5c94042d7ad4a17fc3b586f90f760b5abb0c10706555d7e3d5878904095d760ed834d10e118ce3198784ab6f00ec36e95b68ef700ec05386ddaae608120d4c1610ef61b720adcf8b25d60f5c981415782b606a40ab575b835a06220c6c52b12424fb40c65759891a5752babc3cf01860a5ab6bd74100da5b5abaac4f309e2123c2725753815a250c17e898caea31464209574f80d208b2ba6c24504723baa3b8c1e10ee15d2e9bf82eeae93017c27257478a761bb2ba2ceff22c60f6c8a1574387b6459aba0c06d04555cfe77f823b21f54e2e332938b17b5554e39481e12aa55cf6afa8384ae373becb8d913e903b2074b80573b82ea05b41b5573980d6135c1e8432b86560b22b9bc0d71f755cc60f49730ae6b0b7c0e9573383c25cc621c96f6ae5f0ca4177572d9f6e034477d572b8e4e5ca60f1855eae23449cb888ef2ae4f04e42ff572583c6588ab91d2a110c54d8e9b18218ae430a1454d571fa90a0c4ab85ca0503c25c2a34fc69f063924964928804ae3b3bfc8a183d722995c6e1eb914aae3311e4279571787762cfab8ac81d0fe15c4e0369432aaa7549caa98384ae230f5c894570f85ee27dab86c2650abd5c2eb7b8b5eae1301e455057078e4e588ab82c1e12ded5c0e181830515415c061dd84ccadff07a4b7b56fd815a5bee58f830313e95be605689f505fa2c6a9f1d46327c61f6ab7bc72b268a1f6ab7ac1ef27d15bce7a580d11ff95bc629f86ecac47588c2af412f8a8a04bab77c18114b15bb63ab9416add71a7c27955f3abe6157ab74c6650d1557ce41b80ab8cca57ca053c0ab0006029ab73c06328655b9676c855eadc705ac19f56e1860a27ea422c8450d155b7e08182c6a8db2cb458e834906962c7ca368a58adbb04ec2ff56db80c60f3ab6cc61501e60ae2b6bc6052d2d5b5601e8bdeada7047c00680a8ada303ccb3356cf813a09c251fc485147d31262ca8c4884af186412b55e580765792659c03b196552aeaa794aa8443180c1104bd783c62f5aa83c70d2a0d50a60f19428a1eb175c87a4f918b0e3e42b66c44901cd083e04b820e8c73164431c4c5f8082317aae6c03b2b99156e390855aab5700c4ad554ef887a53baa97c1dd2a5d53ae39194ea97b7077c5ed475d887e1d72a59c44929655a160839684ad9700ec10256c9807e08126e4c47f1b914f361bd93ccad8f00f41d8537b8b264deaa94c51f2a5152be29f94aead8b1c9c43b56b5849e5ad2b61c73727d15a4e0a29692a7ff11149ff55f18b4257c262cc04318b15536339954caa830d2caa04d5b892a356aa85c53d2a1524860ee8920a83f0e74a0f47b183ee1ec2418c1f310611f6e39587daaab71284aad53fb817a4feab60c1b7038603a2470c8e1087223b2b5fc8dd053e22d2b5ec1ff03fa5aee1b2836d02d60d0aae9c59b0912574ab34c4852cd15ae604985d104b504f609e826cad6f011409654858cf65212b5ac59d0d365162b59c5a70b521c72b58c1f30e721e1c100553783da54da16ac66505a95abe2ae8807083d5ab60b68512ad574c0497f84f725e926ce4d9843f08762ffa4d9c9c5087226cab54cf8907b24c02b53c04701055a9603c82f92a455a8e389870d0c5a3d42b50c06b07995a7eb4f83db07b24b2ab4fcf6707aa3d72b4ec1c10372067aaa8c01f02865542b4dc5d708015a661288088ad2f16bc1e7569580ce074ab49c22305d92fc621d8bf097d310ec5f4568fad1e5a46b4880d301b23f82b48cecb01ae3cb2b47d2312d1b3de40689026ad1703cc544568992e22c8421e8b28841f083c64b56878e9608dc1198c38ad0b071c0e296838c4a0b22b40c557017a074ab3fc1e102a959f64148814acf729c45d68115142917f62fe858cacf3188432956778e0a1c34376567583de03a29ffc1eb27fd59ce0f68394ace31124305566f83ce10f4a9e566d85ee0bd4521566b83a206fc6845669807e28fa6cbce672c1a365ab33c615056d504639381e32822132a6e4c0f51b91599630f8476acc7363cb068e58a733188432a4a89807e4e641024a87950e2a22b30c4a92c11597e64081831a85597640e8864abdb13dcaf68c4ea80f07cc41894070f61) (ReplayFast.packedGroup 6 0x5e6c3e187db086e1f4c3b7866702ad0d0659486012df64f74b6781eb15922d3430088f1163e1c34382834106ca51b49f185190a3a239446996f886832c7c2fa81eb0bf61c340b583410f864f8c21b85190a3a522ca8796bd11ca5be21a0c34506822c6ca4584371db15be60f5973095934f74b6781eb169a5be4478c8f111e62b22b7cd3dd0c022d34b6781eb0bf60cac38687050e262c7cb7c836528da1f0c9f184370a321474472816703d607ecb9056f98bea07ac386816b2df20d14b5e87c327c610dc28c851d291623941a182bd1ea15e6617582e9028a08aab98c7c3086e059ab67c60116ab2cb458f978f14b10cf615e833d2d9e0cfa52dd78f14b52d363008b4d166e0c5c32b8b552e615c0eb818b40969b18042fc85fb06561c14b7d9799165a2d341a296f928d95cc627992ac969b156c5a0973116995e665aa865701165e6c27990eaae4b1924b78c70d0e0a5bc2300c9f50c0202b2564c44902cd180659486010bf25ef2300d3dd0c022b225a8c8d911ae3d42564c7052dea0bc40f197e48c031c149ee81ef072e17ec195871315925c9421b85f50bee522ca3c860116a25c8446a81678a82039c07496c102ce067c0229542ae4310dc0ff82ef29ff07240744b518bee17d438687052fa22d441b586492de12d463868713057a29a6bec82ee91cb0eac1d4850f11d518069ee81ef0bf65c9421b870515920cac2fb94790bea522cb7a8397068a1804a07865711ca13b45aa91e322ee46dc119972091cb17dc2fa871302920bbca5284f309c1180638987050e1a0cac2fa85f714b21c9c17881792f321804534877511ca146428f8b510dda53fc30f97db05dd5c9638293dd2dea1c9c0f182f10bf60cac2f787132f5220cc40185f50bf217dc5908b052fa25c945df8b250772052465295c7af4a138a76cc1e32f523b64bf453dd92e24f74ae35477968251dc59755c78bf6571ab7cc5f50e1a05aca87833f03fa09c415e97dca7bb02b459489712fc21c141c993e9037206dc0ea832b2fce4f74b7c57e78e0a0e4c9f481d50bf206e40db832b27ba5a24bf2d7e71db25ea29eec5f70bf217d41a2871305d60abca5297e50e4e1c342f78b212d122c74a7797a907ce20cc28b87c727ba2c9abf4c7272dd15f9e39396e916355f9615e97d0afc7118c27057e18bf627d4bce82f10e4e0c2c58d897102721d72befc1b7072d5f760138f50a8ef04e4a3b57db838204aabecc1c106855ee60f594b296ab5ee45964a69afb22d543008a68afb3156c591575b8a82068a41ac1fb03fe0ba2344ced90d111dd60eb947f106e20d43b7877528b75d6c0aa4ac986165bd2300c1e32f3251dc2948ac9035a516a2fec6010bf95f5e27586a6af6b077cbda5475a8ea054abead0b921860f5c77157d388ce5ab2b3fd3892cfd5f4646a88d30b195f2627397c8af9f0eac1d388e9194a2362be6c74f01515f2e46e88df0b195f2623197c389c213740a383ceab970eac1d384dc966f572c59b54a583fe0eac315858c907b0c2ca52821d10795ede44d889d0b1923be47688ef0b19239647288e70b195ece17b96e8ae4b198cb92547783c60454a3b8ac88d5f01ac17744fb8d5e059427d486590ca1a2abd7c59504095e9623184f2ae975e6c4fa468da6b2138a344c68d0df21a22b82c6eb0cad5c0e14f8b0ea78b5ecc4bf4b0d961a10e414f8b3ea3b310e4598432b93ea170419546fd813609c2195d7a50bf60cac2df86fd0e1a1c142ce86ef068a1bb428c97c32e062c7c14f93e315511bf619586fd0bf617045c1cb19155a0a7c5a5432b8b7e5edc5c197af0f6a07bc2fc85fb0aea15cc2b8870d0e0a0caca07835304de167c2e09479278a13c41e591d9295e022cbcd90b907aa430a8ecd1ab050a4762195c6fd0bf20cac5b08439169d0caebdb85c10dfa1c14bd796f517065f241d981ef0f6a17e42fd85750ae25d2c5b18b61169e2ab439381e300f2157ca8f88331672200c1959705174d5f26bd781ef0dfa17ec279974b8ae21704a3c9163235608cc556432b89e2123c185814906563292b52c517038213929e2c1ef0e0a5bd4389835306320524195974b09c92e0e2fd85f90dfa16fc3038b830e1a1c14a5785fb0dfa2c625c1cb83161b2c3421c8b14970713cc58c940f01165e6c86b4b8182725a9255acb8117122ad45bd8b8300f204e442593c52a4519a605a813f827e19a2be3c13b0ee15f1631b8abe86471aac191570587ce102a3e1c3032e0919a61dd86690f8553ae27894eb09e50cae38d87190e265d041e782ef003e019c19546fd8dfa16fc05657c395562d2414f8b16af831c8c2ff4a8981ea2a22bdfc49109c921b61a68a648dfb170437e85fb10d95ee631b8b22aa2f277c14f89f290db2c1414f8a9c8dfb17e4390886d154227ec5a38b3f060a078cb84978b08722d0c2af951f2a2e588c41b8833165e06b437e87f310ce20841f1976b07722d04652844b08c22d1428e84fa90db27d4bdb859f2f5e1c14b7a82f12f722ca439081e30d1a21b441d975128fd5ee62fc8b292f725ef621c8b20af7710e455157b9965218dc17887210cfe078c2af88371066219c401868b0cc617e42fd85ef0e260c645918b0516422c945d380b5083e05241f383b90816138c2478ca4af6f1124bd754eb88c23292a3cd4db28f1156e0f1855b0c6e1bf4a7557b580ea)) (q (ReplayFast.packedGroup 6 0x10e43938804ae1b02b44c8830312854bf696f92fd07ae3dfab81c36704f157ce5d58bb3171a1c9c21e81e72be55c0633282f727d926be02d97789347169c2e085f50bf20b5a4a2c9a3128a0c0c17e899e934726bc4a682f513455be639196aeac47079c393843f2c455b3e4ce834d12a15afe15181e528b6274c1a68a0ead7b1c9c03a843f0eba06c4bb153e18e1a1c149f0530587ae4c12a03c285280d5aa6b549328ad4b10e44dc569f8a6e11dc25e4bf197e226b2b48c2a316dd5a3677f83d9229958169bf962b097157d67e482851fa5571e7a780d1200556fe9f481b905d93e467bc8f91253154be21f952188762ef2a52d4a51e8d543e21c8992a94b0f649424bf7ad225a325f3c34f05852d4613d801d29952a960568303176e2eac5d98b69175e1c845524a358342129c0ce48a98e1a1c4cb524771ad9a1c4c3b8844914c2094412782ec8ee31c14a528770903f173c62447718ee25b3403e881f0bf25a5c065823102aa22a42248b3314c20a0412885c116a20d149558ff92262464c942803b0b2a1dec02d85a5040a1e1c3c587930f5a086c156866503b64fb2454c07d0bf25a5c4548a43146a10e42248a6104a217045a892988ee35b3438297890ee11e2682b803b1f491dc6a1096cd02aa2ccc3b883a50aee01f42fc96970c0e094453087db2a1d1dc60aa96cd015a2ccc06582310ee20ab43d5878917cd2fae3908bf697cf01f42fc96970462181c12885c114c22d447fc913125562b2601d97ae8ee307843948b330bf201fc03886070b821dc49c78281159204e41a28beb2e662f9aa8bc44908191dc60388281068a1dc2a87c4f129ff4a6493b83d52509529617896f5284151b653d8b6f17b22ef45ca946d1749522e04e94caa8ef0a040aa546d83ae0ddc0af86ab0cca1544ad343e3ae1a0f8aa2ec043007e42e2a2dc72907094fb6394973c93af07a40ee81e313ad47868da828523c129161268a44a7bb508439d4ba382c2057c5d151d9ad3e3de496d83d725f13e460a890d697c716bc1e54b57ad263e42346d5cb0d192d4627887db8e2613943ed83ab1ea12d3613d828106aa09d2540ca2d03ae2a02586c62116192d0e5d58bbf16d12cce0fe827a831b07740c64b0f96e62efc5e0481f8e361c3438c8705161d201633183bb083e2014401881f10665814b80496592d210e44b24b3180ce0f3a588c5d904e12c3ea20822e961b529425e4ac98bee17e407396db0e263d44aa887db2a8606e40744ab5857a0c5a552c1e3100d29a629b850e94c306e4a7f45438606150a19ec303067925e600e83ce91e34ebc9bf84e491cb14a4bd3481d82ea207246fc5370d811a2e331868a919f14ac9f6952e916b045455f481d8a6e4f923edd5c709c91de609c978c8df3187c32484f32f8517fe148834287bf14e4be9432b85fa3b6216bc7132d264ebc0a49697294a13920aac1550b8a2ca4bd085f70bf217d40aa85fb06561c142f7871307be0b5c4f995172f6e27f44fd97c92dea0c344ff813f13ed0b5e2fb85f90bea05542fd832b0e0a17bc38981e305ae5bd447287792f92237c1e586070fb601e42ff82ff163d17fe09d92812f065c5a16bc713065605542fa85f90bee078c2fd85ef05e20b5c47287792f92237c09d87db00f217fca9197830df21dac40e8b3e8fb72a8454d8aa30e56201a16bc2f102aa0c342fc81550bf60cacbde87db116a233c105813900f20b5a467c7db116a04e42fb85f90e26233c03c86472f925f04b788ab4916b17dc2fc871323b22cc45a880792f925484bc98b328fb717dc2fc85ef0e2622d445b8a9f0fb62a9cbe48f5087bf27d4bd0870507be5bd42fd88d1960a2a7414f8b1e87bf5e840aa85fb0bee0f7c11485f9153a181c35297bd0997458c11991aa87bf078c2fb85f902aa17ec2f7830d0996239458288d108922a7414f8079167e0f7c7bc8b432db65c7a468c6a502a9233e46888cf1ea11de63bc97ca91d320243eb44c99e1e090487c43df877604ec5df88050ede1fcc40f815307be120c264480788720eec2af8807177d239658697ba91bf2d0c553829f162104fe05a8439027d1f6e5548a9b15465eec334413182625ba23bcc7790b1a5afc467477991a20a7c45b46f188d618b2343c1e7087a157a333c2411e2118063ec81e10709150e33181e10e520d34afa887089975c0c552434196822c3c1518978867b04540f0834d0a5a21c43e987d70ede1de4a2d415593ea02b459493dd0682055419e854303d61124b7884132d8212d40cf433da7ba0d040aa84490a8a104caae80e682af0eac1d38ca511d105561a0860127ba0cac38687052df60cf4265815502ae0d1433386490ddd199e2fb85f52fa1055e393832b0fb61f4c43396f10c5e1924343866516a1055639381e30e1a1c14bcd8157068a2c6c09c866502aa56fc3b7862f106e1bc428c947e89971c9c46e88df14ba3d44b929476867b1804b7d83410bf60cac58f866709960cf452c834716390cf61a285f70bea1c3419e44cb8e1a1c149f1851909960d8c37944cb8fb61f4c40f93e30a321f0c21b84cb11ca0ea41d2840a91cb1c6c38687190e263d445f181fd03fe29a2265c70d0e26192415e862d0896119c23184cb16ae147c53046678bf61804b7d832b163e17dc2fa93dd0e1a055c1a28667067b0cf4be8466796462964a2e8b1c82af) (q (ReplayFast.packedGroup 6 0x16c4114463b8ada18ea555caa113be0c0c5554bed953e2aa44ef951f155523960ee811511c92f3e24383b09783451482681831f612eae02d941897474274856848121492e861218f06973b16649254b938b6208aa5c7d3bb0b32166c90c4b7f96fe123424192a696ff49f4242927496d75864ad64b43a48a12348464b37a8a212142469210961f2124552c6130c81264e4c9920f154a3c8a4c9c993154a0f54792499393263ca2552c3d907b6482a540d17f1e3e08dc8854a779e5a461411b911894e7487490983d71e59286e50d923094df32942784a459ef2458c11b91aa944f173c8de4a1b9e5a0f6c9094a178c565c82505c0932b092826ab9820093b700fc76d49b9807e56824d1c59327f9264e1eb921a924747cc8fa83d71e3d240e91092168fb71f6c4814911966e27ea487cb372e1e2812482c4f32f7e13c2481c9d7150123c60f083030cc64fb237cd66d0df20c0c51342d38cca0b4a451d391211522869a293de9013129c27947db93ae07840ed89da8f9b13cc23284f08f97042c25e477192421f3419346f9acda2fb22f7c3d72011157638d87190bb209d4a45809b03a5107631b85270db50b5e0aa82d72f4e055416b87052a6e157437c855d02aa0b5c38295372d22157421f80ad0aba077cbd488330e4e152c3b8815505ae1c14a9b85f90bde10745db97172ef22d0c9bf87ca8ee315740aa82d70e0a54dcb48855d087e02b42ae841d0fb515763b8870502aa0b5ca9b89910ee226643b885f92a1e1dc4382815505ae54dcb86841d0ab91f6e18196f6883b0b5c0aa835528ed0b5e0aa841d05ae1f5e1ae828085af1f5c16b86f994120a8c50a42d78fae17e42fb85f50bde02b42e086f905e25cc4a1082d72e2d1be620e815516661f5c05685c10df229c41518a6a8df35a4439385f90bee17d438987db2f4224342c695450df25bc4b3d47db85462dacaf997328faf1dc44a187d70ee25c342fc899912a2264c4c78991068e5cca3ebc155083a0d5ca3b47cb8e26268c0a48a448ef33fd40688f42883f07f413b441d8ef2287c3bc85f90fb654843bc8a7b0fae1de43ed85f916fe2f6405681df0e0a05542f78713083a0bc417e839327d22ef45b78b95068a0d3c0dc855106ee107a20ec7d70ef21f6c5ec85f916fe02b40ef8155177a154439087050bde1c4c5b78377083a0c2c1c993e9068a0d3c0dc841f974a0bac0af86ab055e4dfc19287cb101206d420f813b077232945e6441d96de0ddc2a8870d0e0a17bc5ca813928da0d3c1cb81b7067e0abc9ea82d50f7e20240da841d02c20f9c28b8bd08fb75e4c3bcc7d702aa1de43ed8a23087e17e44ea8921106e1ef4295872303ce1c1438685ef0e26285c45088a30be202c4b578a1307720d3c1c9839705e20c2c0db81b914220cfc15793d529be139450d47db8ee2250a3bcc7d711e202b44dc843f02aa17e43bc81e32f5220cc40187270a9617bc5358a73015e107c1dc890314da0bf43ed49038e0a17bc389830b07264fa41a781b914de0bacaab937f0cc6329453b47db83c65ea441b88670e4e5ba4536477983c65ea441988030f8e1c9c38281550bf21c342f787130ef20bc417e839327d20d3c0db81b912460ddc057978d29de107c1f383a107721f6c48282ea8fb7240c2f88b8a8ef3078cbd4883310061f1c393870502aa1c342f787130ef202c4a77841f07ce0ee43ed830b07264fa41a781b70372248c1758377120b0abc9bf9541194a145c5d08ba328511f6e39381e3121e241403a978b0eba2e4c09985c10fb5243ebba88368ef320dc3de87050bf21c3448789110be22e741a78393072e0c2c0db8b8f0ef20cfa4dcc8f1087e29fc05688f102aa1f5c0f197a91066200c39387050bf217bc3898b0f17822dcc1dc80b106ee26e417882fd07264fa45cc834f03722ea4175815f26fe50a46528bce937317e45e081e32f5220dc3b7872703c61c14389978900ea5e2c3ae830b179e04cc1c993af09ca0d3c9bf48f18fae1dc4056899d12a205540f1854b0e0a17e43b88713273620cc47882f12ea60e4c4c28993068a0d3c05a94a9131d23c62fc8985132610e405a81e30a5617bcb7c83b90e4e078c38285ef0e265eb4403839327d23b644cb834f037223c44c649b7a6fe32923ebc7710bf226dcb4887710bf226dc05689b92f4a1f5c50a49d380b6086a3ebd73105465afc4e98a0b0fae10f441d892093731dc42fc89b7015a5d8c53889b928420bc42fc85ef13462a924dcc5ef0ee217e44db80ad13ae5d8c5db852b0e4e2da40578bab087a5abc1dc89b8abe71c9cb5e81812a8926e648585f90bde1704af9971702921f6a4dbc9992e1a275c4a189912d9e1cac1c287d7107626dc4dc939b12a126e6b9989b8936f25644e789b712415eaead8827aaf4f0d8438687050a8a1bcaa5bc52d296d4e6e390939aaf4b283c1518a30af432eacbda8baead235a445d94beb8e522faa5bfc0b1015e2dfabc9c77113315e36488890f0be22e72bc4cb9917b6288abb1d7312ec55de65c697ab1735248e53588f911ea248c5b35763854629acbc78b729687200c5a18bb717360ee4aab8ca50cc62ebab7bc1e705465bdc5b3834916e55cf60f4855e8abb07a4b7b899d0692263a06dc0db0ab95cc618182a314115c860858474ae3f3d341eb927cae2f2ecc5b48baf17561c9c0f38806900b) (ReplayFast.packedGroup 6 0x5ff445484db089611849af8c5b07b6387a1e3d5492ffa24e42358461075622a426d8437078e0fac9af83f5003217f421643eb9c3e0f5471e43c7affa0fd449c83c72a925ff42358461075622a426d85510a9a601c9af80190b1a172472b8d3b1d36522c1f55807886e103249cd7fd11520fd4c0589390b56565cc034939affa0fd4c0584db086e16ac49c580b886e601249cc3d10026019c9af893926f1601e70f83db18c155262a7854b179a5ff44548437300e602c389870d08525524270580b886e5ff4c0681c93015603621b88a9300e5ff4270870b3012602e1fa9378b013070c2158516b00f137c26e81c90e2610ca9c5c2fd271522a62a6854b11522f42c01c1c909c95fce0e1851692371ad428b48a98a9e152c5e697f3300e10dc26d82c10a9622a41d398091236600ac04c5f90581601e21b97f30582601c2679804b00f153c2a58bccb00b17e421642c18aa2152c5de417582ea0b02608d379085a03146aa49398a9e152c49c855117f61534608893b0e1a17f42338a68b00710b49bc84cf078e070c35e8516915322a421646bd8d721af42c658018bf24de2bffc0bd08655ff62a6854b17a15fee3c88ac8afe7152cbf9854d17a15fce2a8854b07ea2ef2b3ec5a90ce61632b1ac72f0c1552260238a7ca89f012424f935e9d27121c749536b905614c271bc81910bd136e2cf84da9a8f05e43bd4d358b9e4dacbf54d27afd65fcc6174c5b87965b6c63084cf18b533ce2158b3089b7136c40648138aa215344094cdf8936513a64fc49b193d312e07982cf2ccd30be2a6854b1a6930a62a6854f0c26115a26dc4db18521e3c4078c990aa2152c22080d71b4130a67148d2128d232623fcc54d0a9e184c23e87f92cfa115a3fcc54d0a961b4c23e852e8a071fe405444db8af215dc2ba858f0ae215241ed83d51a8e30a46308e3d184634ecb738063008633b473f84db185e0ec49d18479090e33cca278e93008a0404281802d0182074c0cb9472985f018c2bc85770fba1f9c9bb87912fd6395c4188cf3008a04041fc802c985315d42b8854d0a96337c6178c4b008633b462d8d5b099e30a41e8848d2746007c3f194391056123c69a8c6699db15342a7948899bf15342a78ced1a4e010c66f8e3729131204309948910c5337e2ba858f2bae5754af48479090e12347198e41193e337a69ac6d30a5d33b62b89597099e5fec69a97fd08f2123467696350b8613cabfec0430ae2565c267806310c61f9c3c88ca7159220c4118943719d95fee2c7854d0a9e12043098457102e1f8c1d8941f2fe3010c63f4d478b1e15c42a6854f1c8a351c6368e9b2b2e010c2678e870902184c1d89489a912115abf5c5510a9a173c1f54d058462021a409c09507d92036bf58d05101a38bc02083db07aa31cc7508e4b0b56565c2678e8d09065fdc40b87e30762166c6a6480dafd634142a8880d18e60f640198e4b1d42167c2d597f100260f4466084cf01a63a3440997f708fe3aac2038eb12ec63992409c5510a96204c4058440afe315342a5935f08f2124425197fd19812036660955d2fd63414bfd880d2fe15ff67558e8d03065fdcb3e8530afe315442a597f0aff711e42a6854b102e20acbfb8e8d092e3aacbfcc1830a615fde2a6854f01ea1162bfac3ed2fe74ddc41357ed820200b2bf5d7ed2fd55fc622080d71b855fb6bf897ed18e55fc66e18cc101ae3534021859b0aa2152c1ea8e4b2c6a08c4102878f101e1102bf7c61908bd5fb61ed97eb9c5e561c75057e98c320adabf3c73107255f962e783f084bb166c12e57e386fa19c438e57e1888e02ecb899380afbb16fc2dc858cafb7257c03a89e2afb301e403b8942afa719dc27154f5866253d2be8c5fb27025e4ebc98298af9715ec2b985c6af7f1894162556d8b3255b2a5ac15f296a0c9ab9ad73527015eee00e80bf045a4e02bd6c63701595eae1dd8c00950b0eec54246238c4e188c38e57a78ce61c7431384e4af4b11f48a057a1890245b2bc9c0bf04e55d7ea1985ab166201b49c042a9aebe0aa2bc6c5ad04595e2630e861b0e395de61269458aeef1a74b824df58e664f3a146c0b5051937ce6fa8df303a55dd6336866b0b195d8ea0b939507dd133609d84cca9ef077ca7b57498e5a1bb21afc35f0f695d06224840e89b7136c03583d0ae6719bc271573187962f8cb90c5b30e395c7ebd58410a60b4bb49828f8cae2f5c7c945570f87ae4862b7cd4a3053a18145f156658982599425c56f7a41e48cc244908896872d0c90956d78afa2cc2b67c08500ba018c21956bf80ee2672b3dc3d100ce4de271dcb1d1c762cb2b34c729114307a445056198b7e16e435841218b761704358411b8242001408d55f384822b22ad6d6c303764e02840c183030e4202aa8ca4b15ca0d2c569554d8b3259a25f5c72717d5548633997e285ab0bf416a4bbf8be62efaa85c6732aa10f7e35c83dea9df19ecbbb45b78b6e5d02a6fc1432a9952a635e950aa9171654af044558746115220dc551083551de0319748a8eb01045ef45b18b625b5aa36ca6105d9514627284f0a853467411a9142a833078ca3a53bb802e007c043539184924d163cc87d2866b027419a810702ed4a9e00c8021010d49f60319696a44301845c9520b8e1a1c4c27281c10a2546f61d890a58a5e2cde41487e091472cdc45194509db3))))) (q (q (q (ReplayFast.packedGroup 6 0x34e40b2c0950b9e51a4a6187870f1e4ddc3ab83f1015213d41a5955b04ae39f208bc0531c060dfc1bd95b11caa33c42c98cad012a060405487570f1e081c69c405386fe0decad882111d3e0eb40298b6b00af1bac208405384223a7c1bf837b2b6239543a581f5195a096c67885cf0b26084c8408e7d068a308c0e581cf06de06f40e28179033e1bac24c97771be60b3c36d82cf01e6025401e85cf0b260e740fa80a90e9e1d543ac80ed26ee1e1439c87650f8a215415983f107de1ab430b805700a6083408b937b02ca17cc0a783072819084e1bf837b2b62096c67880f3195a0d141088e9f075a1d2c20886eb16d605e45ba821504261b6a5bac37f06f656c472a8095007a0e743a581f52f611b6e28c837b06fa0dfc1bc8b7516f62ddc3558b7903d21b6a5b5c37b06f20d9a12dce5504223a7c38881c50ad61454748955b1cfa13dc23d8b6a84230dec1bf8d3904223634ad88e55174632b2108cd39008655cc2408e7d2b12375430a8593073a1d2c0fa85d1040e1e1c9ba80ed0f0a0844b33800d1722096a108c74b04225ae46565573995a507c3f3879128d234e2a53c58308e9527680883d520112ed62aa8bb4a90715f42ba85c69a1302ec46fc1eb1a11118623088de87d707b41f554438c2603d4abf541d82e211a42885081873a317c30c94829d5b16641034ea9808a5fb23bec37502721df274ac74b185a08ec6884e85a2e6122c8bb4e758e6e0e4a72fc35d2fcd390eb8994849c4f1cdcb7a4e25846a08dc78f4ba1974245fa5d1c5952bd52dfe5bf8ba29c23082c43b4e0b8af6160c16497989c0f5f145634db9942e32926cfc0f72fd1170e389922105d916f62de85c30b19083e1078c7c92231c2c272490f921e2442051c03b040e55cc0514d1f8ce20baa67cc729027659fc34543078e4a1c84183499f933e09ec67c4c9788465b9a621c0d10149267e68f8d9f192e36e40688c431c0e267c1bf837b2b623844713874b15921e1c3c993772bde0fbc70584152dcd36e66dc8e079b3e1d2c1198d1e933f367c3a5871b0e120df41bc8e0705420a7c1059671133d381e1bf837b2b6238447138c970b9e347c6ecc5952b3a2b226dccc9706fe0decad88e111c4e347c6c9cac9007635c6b76878e99f30dec6cf8e2719f235c46dc829f1b2536e61bc8e2719f21d2c6b8837d165e082c1bd8d9386fe09bc2e48c491a3d33e66cf8cf91ae136060128015024d35c61bf8b049a8711149bc4cf98e960a146c04cb78e66182a487c381121d31a634d94a6984b43a49758483266d2fbe0f081e5129519a62f98668975742047cb81851fb11f260fb80930e711efe34d84e880ab01546a1456183ea2eaa1e1c5550aae39fa0dac7190e0e182a02ac0551c4a39d4aea40558ac231a402a8231008e06d4ba08db9010a08cc0308d70836b32dcb068d931d521654a3480598f16213c9d84055996e015472f8ea915921e2c427960d1b261744ac040558ac231a4a218e2500aa16647568c331d29015665b80950ac231a4a218e252c26390c01d81f3040a01640da949d00aa3ab20dac4792ab9016667c95871d290156c04803b040a1e34424878f0ece1e1c4089375012a0e7c0f98c250a92155cc0380112b9a358c08f86412ada016c02c80551c0e075c0bd87450efe06d441987c90f7e4e6ca9383f31bb25504b03941d1d0a364c22d832907862fbaa4ec78f2c26390c1cf949d300e004402d8d712acf093cb25549da93a33e2a21ccb70076166c102878f0fca0ec473ac4791cea3ab4aec8e949ceb12342408e9519f258847424561996e158475685992886397cab3980f2c1a364c20195b701a639d2a21c5611d5a166465b94432acf09046dc5443812a00ec102878f0eae02940688db88ac332dc01d81f31b72090406885611c860e7c2ce94431cbe0254c058e25014a58c43a78739300e559c67c5443ac1a364cadb85951d5115861209631007615542ab94431ae2603472f960d1b260a142b0580fb0163892c06c09501a200ec05287570f1e57cc75456318aaa155c02780512c61602e2aa855707ae39fc72156538b32594c552580781ea03ccc0358098c2a184cc03cdd92c0e3a12c01c0f5090a5ff6309845ca12b5ff484c848121295ff6246848324c115860498560aa9305c40864561aa92158c2b09363a6c6096aaa4c20517ba1e1c2b4937504b52f765ee8204aa3716dc0639712a97f14ac0ee86daa91706e49f4464f8c9e191c2c64e7f8b560f2a71ec61f093a194a5b8c53b17fd0f1e0b983c681cb039416043eb86b62dc2072c3eb086e4e1cbfe8e3d01ca533c37285370cb50e460f783909c7b5ff4072861f270e1c14380843707ea10b4c04937898c3600c2194c5b87ea52fa5fcc61d0c3e5ab2534c5ab2b2d22a69f48366901b167432944db832204a21f5c59d01c90f1e0b8802c81cb5ff445484db0aa2153c2a583c717f624bc498880d07d6039453483b70a6e118433b86bd127216341fd850e94d338f41ec8c6081cb22a42a58551078e20341f5854f17f65ff426d84372a36138c1db81b9039203946578c6101a626d249cc46b14d120362a58551078e153c5fd88a90b5624e44068a698ce65f0a406c54b0aa20f1c498892f0a9e2fecbfe88a909b620341e786bd0b1a004c49c8bf907f629a25fcc54b0aa22fe49af8e7f0902387a49cc3cf0026) (ReplayFast.packedGroup 6 0x5b740ab4b81874e3bdc1dd8b812f9d544645b942b11c602c447981d90b0e15dc2c2857f11de10f439180db29d301cc44e4295921a5374aad8179004e161414a96c31cea06ec1a9827329290a562c3802b0b0a0a5441e82c7126a544214ac731004e16141d483ab29d20e5c1a986e304e60a54bf99494a9d317ec1bf81bb037e53a49c0871d05c2162aaadc7d71219546e0f696c2aa230934be848c99192147c46554e9804e161438686b704e60a6a14ac02b0046009c2c2857f2fa209cc0bb822d292a06ec0e881c927d20b8414a54e387520eacaed54dd874a0ea4208543d8376525249ac73106a65f7ca1e48af915e14b42958934915f22bc29388b2a9ab19bcae5542b8c0a0e9c1d480c70869509e011801b01055036a0682a5053e2222a06c887054622e29f8c3a7075217e421a5345a66a4ba4240933ea4db0e941d5933525d2120c873416d82da538a37bc0c70ded426e1868392924f0c3433882eb03720e62492c67105d216b4bcc40bdac2602f41bf927d2856249484d87330e3a249ca13509b817a426c93e942b0112517cbf097130c161cdc39794b303d62aae55588e8924b16cc49296db24d74d4ca70509b817a49f4a6a942b281a0dfcb09806327e25c4c9a98925124e1c743999345047e5234304945929ba163c2ce8089296607ac0438617005e53a49d783292ba2163c84d926b213a5bbc7f8526b8b1e0dfc1d8847927a21cea84dd26b213649b424683b0a9d302f49f8927d06fe584c9a989252856249c38e87330e6e0c72533cb5f16c65e3c5335345a4fa02f41bf961327e24d4c492942b124e1c74399948d24fa4fc4b8980bd06fe584c9a989252856249c38e86090e661cdc397871f041201c404494b303d60754a748a0316be29945a38b61060a5d749a28246a9d302b4ba8947f106e1e64b7d8246924f49f4a6a85dd24fa5354a06837f2c26249aa6ad3832a360a6a493d51b26a60524a8c82732a0e0ce44934d67869a359aa63d57b1acd530e2b685e6a85b110cb89542ba7e249f4b89942b0886182aa15c0bd27e2546c93e8ac501125f84140951b285a1cbc39b8366a84f517c044540da9465384afb53ff8e3a141c5c353f1817a018ca709697053a02ec044537386ce0a0205ec0bd011138469c396e6977f2f7c6954b878c4611d2199d73b0666504a506d5b1082124962d9867b2b2d069e4928bbe817b4dcc2db8063291a5b9cbe5927d1216111c305871f0e061cbc39b80bd01d207ac04381a7141a2de618e946c941b2e0c43988e9141a2d244fd8b0b1c222cba506c29f04af295cbc78b14834f02f407481d514c20a0413d8257068a0ca41778873082614649f881a7070a0a7c3e9886727c628345bc9785170d069e0d38bb2a7e321cc55d93e315854dce9b984452dcd4f9e2ee833104e94e5e031951ca6e71ccc305927d8bf249f29b3c13905fa548a840cabb12be0a8c5574c2398460e5a74fcb1f12e20a9454e4e99a7c625a2748d73722c53a1686b80d71f492ab6380862c95433a1482b4a4789fe151a474caa91542291cbc78aac884323a42104e7d8ae656e272ad4f5071a1c72701d3b126ce1ec26eac61f08e91916322864b0b1936c61ad942a9b1b0fdc9bc4d438cde19ec18c4d39a1d212349a04cf181ae06040534cad8cde13824dbc583136d308e0dd829c9763464c14291c497535a7c26042d78bf60b5a5cdc7912bad2e4606b803b16f70254ac24a71a72e552a485c0bd0bf2350a0d3c0bd0aae2edc486890b07ce0fd41fc8bb10d5214745bd883710661dbc41084f927ce531ca6a8a71035a069c0ae8b9b03d64ffc1bd951100e2506ca438bad089a2ebc0a18149142a19745c6815905f22aea5bdc3f517622edc28e872328fe078c50a4b7783ce5ea24efc9df12ba01e44a049df80ee01d44ef4b758cf65e8a5b5c4ff142d26de13188828567126415947a18f421eac155492783a6038404446ef88465c4a36dc5bf2ee91ab6116943100ca0a6a30bc0452c050dbe022831580c2093c043430788460f3a159c61f09fe11d2158c21d0539062e0af834b031506a629281a884ff17e41e4843284b726dc9d74257802a4fc210ac2512531014e0298cac84271654119828526e5014e0298db0822f1a7418a40539d3234e401d80530e960dec1bf823315921e1c3c793750eae05946c695b12b2a3952029ce99195a34e42ca837906f6014c701817906ce045c36294c282cb0a14b5c411786f60dfc2e885cf1b1a56c472a4053837a07141a2805319e2067408b81811959045e0298cf1068a0dec1bf8cad1d3200e4ac98d3904fe51a4ad8878f1caa1d5caca40539a720dec1be94e91baa014c4cf811704263a442038e99195a39542ca803b02c9084e029899f022e12d42d08711038a146410a82130db23a6210ac3450e221c2437942138a32196c5e58bd90c3e146c2898bd4822f3a7c2cc837b06fa53a46ea8615068a1c44384837f1d321bbc65686d5175200ec7568117124e2e645b982b10f0e1e44acc8d8c80a7014c74c4211890e5b1a029c37b06fa084474f80532afa3752106c4ff2ab5014e0298d8d0b2632b401e8d39041a05e4abb87570f1e081a106c0531b1a32b469c81171c0617442c9837b06f2530c3628366822f509c9ba878728d1014e02980431a71014e0298e0306fe0decad88e5504223a7c2c98117195a)) (q (ReplayFast.packedGroup 6 0x17ccad3493784663c3248dc28104f60d3c13a4915816223f2457c6710d4d1dce1b88377016223ea2c5c1c70e3916164838ca5122d15de259812c8a07140c11f823921f5140e88c82352309113e2cd9770873719c41744391859e367c3d993650eb50dbe5878850825f0dbc0978b811ff2094444e412f86de04bc44e802300360e441ea844f2262458c128839a889f04bc01e836f113a008c00d83a90106021c065823104a21dcc6b8928e872304bc01e889d0046006c1d383a925ea02541c893b901490e4609783a7229a00f444e802300361d5c3c78d050ee50dbe097889d0046006c1d38083010e032c118836f0722453402187730f1e1d5ca0b90108723140c227836f8046006c44e808305e20ea4913836f068a0e42281c89d0046006c043824f046204bc01385851fc23eec7e4859b00861dcc02d85a50f0e2f743c982832bea1d6c1388275059e3fac228c3290501113e44e801b0046021c12782310106032c09783ab007a0254052874f0eb21d5c3c987e70f1e1dcc8b590fb13a6317c3ad96c720ae0b34167848122464d348bb439b889202121b7c12f115e0ea48ac92bd0b36010c11f82050f1e1f941d8847916f6246a097c02b074a006c1d492d3228604bc23c836f201200ec04a839b040e1e3c3ab850287370e942ca92ea86df0e941d392cb07524b4c1d592e1228604bca2e858b08f2161c2bb839b074a0eac32c94d5184a245c1df844f126504be1d2836f25da04bc8a188af08a212cc48a4451874a07cc44e80230036517485c84510f0e3414aa5445187560e9497080f70c320ea496983a725960e6c408845b07821ce404a900886df0eac1d292e1025e03dc8a183a925a60e9c965889d0736166422890b9126e49dc4cd820306de50a24cdc3ab074a4b8444e878701da367c167836f233924de1d283a925a60e9c965889d0736092c8ce805b2012114e0f98936825f0e941cd83a725960ea496983ab25c2450c929812f25da16640f9858700560b1c1648ca502ea245c48c83c108a6402449bc03b012a266a228c6130b3207cc01f883101ea1e1c3c8881108b611741df83c10f060fa439c412f874a22bc097914328ba161c01583a707520eac16382c9194a05d4228493383e616542e7952d040d11461d2914303e60eac97083a925a60e9c965839b25d616542e78919122e081c22883bf2a5904be2c3802b0aee006c259812f0cb522be44e8023003622bc04148eb8b363372457cd67074a0ea41d580cb115e450c8ac94491f7600f404a80a50eb21f9c4e996c6915f032c6b3889d0056008c1d2801b07520eac04382311ece4b4c97084f711d622bc25c812702f240243bd80a70ac61d3c9bb8c4e915f24cca71816d115e24da475c3ab074a4b84015801b08f211fc09690b887230e444754f67913a006c01180870462032c01583ab0b36010c102878f0fca0ec423c847b0912437c09481790ef640ba6b3c02b074a006c1d4917325d24c642cd80431ace032c81b8095014a1d643f383b108f204b49364d67a84e22725e9cd67298d2e0644e80230036021a5bdc02b0036570a4e9c59322e9246e1d483ab2622120c86648db806a1654ace8204913b0e9446d914320120e9446d8f5d006a246c11883a925a622740688b7a92370e9446d8f5d113a246c120914292370e941d388db259615dc2bf91d90b8e110ca6a88e691e716945ee48cf8e46233a477c735072523ae1c1890c91cf231c1dd88c291b70e941d3971d113a0ea446d83d70482239a46dc3a71ece0e941d388db23b20eac4838ca5122e0eec221891291b70e9c1d280230afe0b34b8e88f311b608b4117824d016223bc7a348db874e0e942c382cd00560b1cb8e88f31e6e166c46d88ea91e70f5c44e8241074e0ea4473c8e725e923be17a88a491d70eac7c080f707523dbc1d38f6703e622741cd86671e22081402d87870e72025476548e7903e4c0a471c4bd0dd612e246dc03700863bfa44ec3a5074e29ca333d73f0466199a3b9c59b04091d8e38587010d4d1d6e2d289d28b170e941d5843da8c24bb4875848326710dce21b81570872244a14ac929052a0d3c46a42959212075c2ac88330f8e0e6c19381f70be1057e1d483ab1235055e1d383a9300902c6058890d003607bc01181572a56021c9e94157815a2294011801b27a651f40388437010e247441e951f120d03762758ec309c902c648680b101ba0b3445687370b0a07b41f5934f2d865f44126858a81bb02c448688a5111e50ac1d383ab115a244c48381ed194a20f448b88bf01ba0e6405640dd80e6077c182978a81632434a6e888f052a03743b188a502ae241c2c3802b059250ac1d383ab194a20f449380b100e622fa058c1d91226242448b88bf015a1544058837302be04ec18294b082af229406e8763111e50ac494890902720dd40ec815f0696244c2a880b10efa1d1441f8773296e245429b891d2cde246206ec88f03b250ac2c385770b0a15fc47188f30aa202c406e883d11b223bc21e8921107e055c3be889c82af0ea41d5816102be23ac0ba88da81bb223c47985190b0e15dc2c2857f2a22055c47788b72856238c05881d9087a248441c875b29d203720abc88f116e50ac47180b10aa207642c385770b0a15fc06880d711de1c8c4908837107e1dbca2697b7170208fc5e988e70a6e23ac0b0877d11b2) (q (ReplayFast.packedGroup 6 0x21243b2941491f721fc36987550eb2212442a88f78c8215b443d48e798aa379431c48d9807e235630a956c8e831d04b3345618ac210322c5c1c50b151ef62ba87bc919f07744674577808a15da19dc665067523361c08bd2919708cc71248c98afa24e2463c03f2f5d0976021825c8e8b16243a246998cd61a62462c72b2e79230e39a909a91835a1c74a427f818a09fa158c5fb056122e601d8eac8423165c10848b78e6e4f3a0f4c1e917dd22ae0728ce8914f03946d6489f81ca385a44ec0e518ad22660728e72912f03946b2489581ca373a449c0e51b1122460728d30911f0394651488981ca39da443c0e51c9d22160728e6890cb039473c485781ca38d2423c0e51cdd209600d82830756519a055c2f90155036e0f380da8f7b15f458647a98076282a3b5c1d7296d1d1633a8b568d3315f4be446918e425daa345c1d72735170e17e8bda8b0b0bd4aa9457f8e525eca2b0c4130a7a1002294c8b321e2442c11e8eee883f107c46945238a3e215a266c0e51bfd0eae47b83a983f607f49c143a7887e59a21d2c2e905ce1c0ca45435f904a54ea14ac5ad049e5112146c4cf294505b6273973282bf1a2cb2e84cc82bb1a4434c871c82b317ec2e14157808e021209fc01b0d761afcbee41338b4a1582097c5230a5a14a460c40b19756481a015c1490cf65d54a42402782a23cb200dc8650035008e4088dc880370a54447813f004e04cc011857f045a00ac097801b02b22244042889d02ae02c444486a504163c220abc01b004602140ab84370056221409c9783112d05660978733004615fc116802b074e4feca2f8159121a0a7c47e88ff12021cac21c972702d905660ae812e826704fc4478023052a04bc00d835f02be008c2bf822d074e4feca2f8133125a05644954133851a082c099428d920223fc0acc439113d04ce0ac813312010566015939127bd04ce015812f074e0eac498828d0f521dbc3de9533127619bc27288a7026607840ac435f921a008c097801b06be057e042815f11390d7e097873302bb008c00d88952de9009e065813f111e008c14a812f0036021444e802702ba057e352802b1e3d057615082a51229009e00d802301960214449888f0036008c065808502ae227409f82950afe08b4015812f004e0e941d383a9187e3c2479e8c411e82082c34d86072e2e248c2f68f4b0b2e0a9470180b1121a3c5c9f38e7482af2274015812f074a0e9c3528f3d0b0a3cfa09fc88f00460a542bf822d118204fc443815d086e10ec0ab88c282bb00ac44c813929ee077c3b78837119600acbe097830ab223344868519281e538c46488aa827f517c45c801b0046021c44e889902720e9c9fd88c3016a17cc2a88375005604bc465952303c610e409f97c10ed61dbcbc188c7119a1d1441b890d09ce0d7c0ae8559118a057c42348a18be604fa44fc02b0b0d223e44788a1116e112444f48b780560e941eb83d9089249ca450c07111272274352812e911f223c4498898852b04bc14a830f0036008c44ac0870d4a2272447c07911f5161e39588a0852b219414a812f074e0eac65288b7111e05d4a32942b0b0d224e03b8884911f07249f883a7075632942c3d44d00560e9c46a85871132221c473888e8b0f00ac1d382a5112a22142c3889291ab513401583a5074e248a45bc8650046006c04396cc914b0f5c620458780f2161a44fc02b074a0e9c93783db2501223e03a8f3e8b0f0eec79f458587aa3d0a14ac12f121a1cd4058886528ca522c0ba416d91320a7c44f402b914a16140b682f1025e161c015857f05920a54338888f01622434a989798852b161409788b72a620a5245fc4a509d50a5614a890c916f22fc17c8906916738945d0458590ca22cca328585116e0bfc17c890d05e204bc39993e9037205d446c458590ca23542c2890d05fe23ee03a88868b0b008c00d8083113a04bc350886511aa0544459946505e200ac1d283a727d20fac0dc812702ea161483183d720c9235643288b328ca008c00d808305e204bc39988d5121a4fa40dc81750b0a3bac783823f117d235643288b328ca008c00d808305e204bc1d383ab05ea0bfca0688c11e4a32940ba88e703924fc2459c86501620bfc45f48b18eb632fc22748ad8b4a03d42b04825a6b620920b6c16d111f0bfc45f88658b8a04ba14ac2f5120d05b6178812f121a1cd40b6839282eb19c4176416d87560ea40ba890d05e205b4097873510ca22b449489190a4a0a52432c3512ce505b60b6890c908f211c28d85291161211e4598523127905b61a997e6825f05b4279812e907f0ddc4cd47738d6e0d5ca2a458591f6241c10588be82db05b41d283a906e714fc208433b85f6588a0b6c929015a04bc1d383ab114a05b405888fb06760bf4537890686772294056891d09e2152c19d87210ee60e9c1d483ab194a241c09c875d111e21941b988432aae1aa4484817512310dce1d385f327f6244a19dc3a70756198c332858482db02b4390877311aa161c01583a707560c0c0f0891d0a965e3c1b988ad106e20fc41d816d0f7a219c3ec891910e24f7c3548345069224240b58b81122e3294163890706761994a9388fb0512211a5c0c7210d150dcea31851d2f1e24640b688ac852b2474456837305292dee18280ac900f17cc4034b0f8872527a4e9c3012f1d05b629c816c9337) (ReplayFast.packedGroup 6 0x2a162aa8557150a2a326dfcd371a79363e2d6859d0d3a544a57bc4011c2912de25b8dbf1a7912de25b8d3706c211e46b68e210b36376c66e44b7896e07cc1b084a9096a58541e18d6d19ea3a0471f805b007e0e8c07a8af71cb258346c78cb10126060cbd84af7878638fc27b8ddb15ee09446318db31962317c74e4af78aaa154c2ab8aeb07762bda6edc2331b6536feb2c84b69b0b0b341634a518a3a29426b9c51906c239bc30684791d4638845ea8d3c9a1700ecab64c359a1630c41198c349a1708ec1208d0a982b2c9c594851d1659256e1b08479171e344c66e8da28bc7318c1ec8e7089fb0d8428c84bb2c0e33d4658818309f912de2aa8557182a12dc73f8e4c896f30542f18361096e256c1e18ce1095638fa6abd7e5001a5ff24adc5550aae39fc70744b7982a15542ab84b70da639fc72344b792b616641b084792f0e1f8c42483ad182a14646878d571a6e12da6abc5550aae581c73f8dcc9a1f1664b0f4c1592b6178c5fe8d0f182a34dc1cf83610a3239bc3068d570b4a35cc6af80431b59355e2cc81f306c211e46ab97871c56190442d87850b9e174470a960d1b09355e2cc9610982b178c4ad8bfd073e07cc1b084790a3235e47598e310b4a268cbc387dd1a6e39bc3068c149a6f15546464d0f8aaa32342f1895b17fa0e7c0f9836108f21464737860d1d3a268c3698d791c621694bc387dd182b1e142e785d11b2d2ff61b08bfd1a0212ac74e4bfd86c20e7c0f987070e1e146437685550aa6155c2ca8bfd095612446838ccd19de1b4c2d28613182a5eac6094c1599de13dc673960d182a333a5fec7070e1e14643768ea3073e154c2ab86d31ada33d42d2960f1d02184c5fe97ab1ce658346c78c158ba24ef25fec5550aa6155c6098c1517fa39cc21c84031ce132a61dd8c0492b7178c1b084791a9e342c6a48cc90b22256c0fa8ca91a1e34bc6ab83a10f0a216c31c867f0aaa13c469e4d0f9a9e3524369895b0b22343ca358d289a1f32a40fa8d368bc7178c6a78d0b1a9216440fa86d31952255c6878d2f28d634a469bc39f0b4a4ef2687cd4f12ae07d46a48d571a1d255e309861512ae34da6abc5550aae168c2d283cb1a51343e1d08ca91a9e16443c2885b10f932a62e785d11a5e583468745e38bc616542cc8eb28bc7178c654836108f2575471884911d4532a608783610a32155465445e3821e0d8428c85550bc6112c654cc8d0975178e01f85e31ad235ccb038d570c2a376c43e45e3821e0d8428c85550bc61304646c6a509e1178e2f182331b7e1b4c775887d0ada1854a628ca92c0e3232775c03f1bb7573c43045e386c200fc102878d0f16212442785e30da63a242488e9c8bc70d8423c86410ada18542f185550aa6376c9fb8e889d531e442274e7984061e343c58849109e19042b6937092b7183430995ff1a6d255eb038d1692ab256c4aa851d12ad378630a887c95174e8c0208de094eb37cc631815119e91efe1c18db286c329d4545855506c211fc73c87bf0b42354467a4e79ac5e0d8654595fd06c239e470d8489011633ba73cca8b2bfa168473c8d5119dd39e654595fd2cc2596a545c7070e1e14643768a8a978b597c6644a8b86c22f1473c8a8a978b154c0978bc50a36148454b4bc58aa604bc5498527151d29d61b08553178e2f1428f8a74979b0eec5e64e79978e154c28e8bc497ab165ca379786964715542a980ef01ea11c474744fd9d4634f46eb848b0b3200fc079861509f90d865ea8e7916460d845944b2396463aa42908bd517b13aa67548bd5964639e42a985270a362f541b08b269647154c5e28eeb179639e41b08b229dd714745e34ead8d4a0c72754c55317a13a56602843b139926f64de8527139139e628c81bf038e068273bccd50d4a33d2739ce5909ee3a0251fc6d3147d39be26095ff096d39a630986151c36581c6e54e4f83c25c0271ac7230eb9020600a8080842b08547bc4e2583c21ca49c64e1786f21cdc3114e038b6e52126ffc5a70b3e2f8c1e795212cad37960a894429b9f03d4241845a9b5b165c24386d32c22218a6cfc59d0d3a4e626c4ca7b0a4a2f42469cb3311a535c635a97469acf1d3cabb4d658cde1a9a1e9cb7507a534c60e281bd033d34162ce865a99d301acb4a4cbf813e177c1384ca3818a00b20abc06302ad317e06880351ae257ca250c4a127dd002e20f93990d625262000c001001604723d0c7a12d71315e07a845c8b0316042bc85c6984b3e2c97583db26552fbe8d58f1107b646725edc5810b5a16ac037802c97a7450c77f803722ea2f7c8ac4bab90ea16325d0c469005904b60248101093e04b25c0c61f093a50e25abc5ad03f6167434b93932f1219162ee858c8b5f16bcb90401b80361912586c01b29c91b6e00d86da936f006c4db4a0b80363aa22dec01b0b79193e00d864e8d7b006c35e499b803659f21e3c01b078d05a600d81688243006c090493d8036586249dc01b2ee924e600d93c29263006cbee45fd803617f20b3c01b02cd24b600d96a29257006ca5549298036550a110c01b0441247600d94868c07006c30149198036526a48bc01b1ea1220e00d8882922b006ca0146b180361ac2489c01b26ad243600d93588cbb006c32e402d803600b22c6c01b0b19242609d9782920f006c9c985dd0c9d240636985e891ff0a4413d815491fb)))) (q (q (ReplayFast.packedGroup 6 0xe7c707483f894613aa3ffc14d081201523d9c4b12c8913f627e8e3e8f4b12bcab24753829a015425284af1c411c3e0308641849a37ea1b0c2cd05890c5634e831c83ef024c0fb804f0f4a0592135c01329ad092e63a8e3107ae39320d4c4f10975053618a826b06c20534255824b0c8206a43878c6e83531d4c125826b06c2053425484ab062a19043d9861303521554278867f08f21ffc31c885f0eae217441f8ce72c1a100c6678c7b281233aa42ec7530c2609ac1b08555062a13c433f847918a658344738c36907f092c0a88deb2c1a100c6be8c91281237b23d9cdfd1a26341a387cd0102a237e2320c26b06c2053425487070e1e146437681bf0956071c2a986408ea709ac1b0814d0956092c18a849109520f0c28c870f0e0e15542ab8e3919de37c462e81510ea61bb451b83bb14791d4e1358361029a12ac2488cef049637c418a8c5d02a206fc28c81c70aa61b14320c19f13b10c563d9836104d605341da8315092212ac25483c3049611e43208de71c9a338471c8d61007e06a411a96528c830d840a683b5062a217432081a9107e1d4a320c03f04961c540e682ed04d60d840a68491095211e46f88e8f1ad23a242cc82350da6081473c87870f1e1e343c58e010f261d9c424884f0eb619043218d0f1c92183417e8dd31b16594419480ef059521761b0826b029a0ed418a84a917f920fe3ff826b06c2053425487070e1e1464376883f1b2e1744a628cc2907f03d41b084790aae184caa6887d10b62044bfe845b0a3e32a23ffc26b06c2053425487070e1e146437684ab078615542a9855709ee300460983bb1c9a33843098dc91c6e21f23d9c26b06c2053425487070e1e146437681a904d60d840a684ab078614640df81c71a52067c5e28a848ea706a41358361029a12ac2548eb31a023524aa68183197918469bb88112bd906a61358361029a14640e384ab037e067c2a98548829b09ac1b084790aaa053425684950352386c718861309e219fc6918d0b1935183e01a82432ca515266c4852b0a3a29e20d4c1a9029a15244ab859704d61554278867f06c211e431f885f0fca0844640454984d60d842568d4e83530d8423c859b19ba06a41188243047e30ec1358361029a12b402296030ffd06a60a6826b06c212b41258dfd092a37c430984790aaa13c433f8bd51a3505363a9824b06c2146451784bf2c0e1ecc4528a71029a37f46e3885d192105365388041039a092c38a960705d60a541b08479029a377c6bc82cf03520ec42cd8d4e835303cc2aa85530fba1e4c076875b056e08c430693bb08ed05360e6824b0e2a581c175829504d60d8423c85550aa6165c9d187e3109229d40a680ef08ee15f430685750c7e19fc2e3823119ba345a0a6c36108f24e8c3f188490fce1da42cb80410e3207442aa85490aa6155c545811f029a053c0c1817d030a13c433f863f0c860a74308860f0d9a1b4c46781a9170a20fc5ff4a75a7461f7407680f314e929c60e6824b0e2a581c175829506c211e466a8d0719a633342cb82cf14e25e1c6644a718c2a15542a987dd0fc61e4c07688490eb6599c31f823101de19fca418476914b1ecc1b08519145e12fc3a98a71114a0f5c61548a584962294b038a8d01e60f5c61e4a8d989a2a341b084790ec21f7408e93a31a27054463a4c4d86c211e461e8ddf02a22a2a546c0ed06c211e45468a758c2a29d4b684a8d87ae31d253ac59727462a2c3f182fd2b751ece0e6824b0e2a0d8428c8a2f097e581c17584791bc6336c7188dcb01e6185453a87b3188e054408e876710be21f471547b381e6092c6f18753052a357c2d2805b059e599c3d99365043608e46d14a7599b600fc6914a7194e2010401b8c2a94e3336c0198c46945f09ac4adc69b2c651d4e1e18d290786383c1b084790b363374125826b0786379c1b08519039a155438a8553046208d41218d61189a5ad414a806105d650dc3a947ff9a26354c11a895a84d7092c0e881cd037e071c3ff826b1be51ffe51785c52cd60222135ca75145e09ac1258715039a0bb469e8707037e092c9f48873046229c41b084792baa1ffc7104a758e0e06fc12593e90e2a073413582ed0d4e2a32517c24b039a06fc38393e90e2a09ac17683c306c22a3435385c5145e12d46d98a750cce278a61ac28104f6099c1b34a7194e234f2517cda7186a28bc69e4da789fa369a546c1d1039a06fc0e394211be529c61b084b5145f0d8423c88eb1c411ffeaf8836108f232c47408cf5007603d40c18a71023d13060e381d1039a06fc6f9426b84d6093c1188e9d18c634f446d85cf0ba2598a135c5ad041207ec1e184c104960d84383871528b21a9caa3864f0b9206d4224826b145e2a343ff4d738482236a3ffc24b1bce593472387ff0486236a546c24b037e0d8428c81c70aa613f425a819f13b229d60e881cd037e071c53a44fd98c60f5c710426b84960d8428c871903a207342aa87150aa6004c00b83b5045a08acb3282eb053609acb1544c18b3a13f225bc045024d092e25b8d8f0982092c6df8d3706c211e4546867f1ae6583c63180351d463a04309956c9ae712dc6c78d37151a19fc6b944fd86c214642ba84fc951b12dc1268d8f1a6e0d8428c9459290613f62cf8e6e898334dc25b83610a32130425b836107665de433f869d1a6e13f2260cd8f0981) (ReplayFast.packedGroup 6 0x446c88b8ae983ea15ba420d37f29724fda2b7c5910b9e0e8427b8613108215bc3fd88171aad2b9e2e780f5074243ec7dd9177012a00e43098591026522b63098591012a00e42e788ac9597092c376837b06cd2a367d791330306412a542c3fd0a2125964b2920494e303a4b60810d125125968e39139232e084c962484b94ea1bb2042c5f9008e29c42018445086a031404243e18776212cb8a83e08ebf5f4cb99895a86e310ecaae84370042059c030805f075a01c40728a75092e14dc25184df01d207540f781e1270205820f0c43915b62bc44f48ae9149a1cac0f0978f15de0bc417a8175159505865298ae1156627b45768af915fa0dc409d80b5077605841f087f30ebd10ee4b2843b087e2bb253cc3bf1bea516253ac53f2ab91f0e0188c428b873d3c1eb92ba83c30784181815f07b24e3a1c1c44727090ac615282a3158e2dcc2e280ad0e522f6421f9535106e1dbc3e183450706288caa285c32d7a043c5cc81810562555453f47c38f86288a1f1c72703ce01dc1f14a71affe5b3a51ec7030e26182a346c99b0d1928de1e588c92c1528be571840c92b7167c2e3495786524dfa48cc06900ca074a3a9c6131b9d0cbe393978527124d9a05dc37903de389c05d871d295a389c3da85fb06f20cbc04e875304e61a54be54915813a074a483c6ab069652fa473c291299522fe22484128c8b0de449387070aee1912458c6530c37186c30e86070c12092a452c5950405015602a8e1690eb0154674486180aa2d5a2d7c0550b5d217602a8baa907f0154483415d80aa05723ffc0552f7d1efe02a93fe8f4b01545c3475380aa39522f6c0550bd91d0602a97a68e7b0154b41471d80aa5cd2311c0550c451c6602a97888e2b0154b98470780aa5f8a31dc0552d65189602a93cc8bc701549e8457780aa1892084c0550211155e02a89188aab0154a0d455380aa21d2297c055288113f602a9400889b015448a43c380aa4e4a1d7c05527b50e5602a937c81f7015407d424b80aa1c720e9c05503a5059e0f58166814746cc0c1803b2aba11e41d7811f001a03d48d7849d236e166412591ab072a028a1d7c7650f1a51a48da439581ae4612125c03b080610248da91a51cda46ca0e8c93b0d4d071e02a8ce9079d06fe0068005014906d6369863b0bd50536415852e80ab07440da814d00aa092c2ab96e707aa33820a6c1b500aa092c2aa85530aae0f54afb8e3f1a6e256c6f38e4d0b2e12349d18a750fc6373442493f71c72184cb0e405583a206fc2aa81b5029a01540e38ceb12b6010473d8597091a0e542478e6b0c26255c2784395ac1206fa0e8ca71037d073630988ac838f06d40e381cd2baa053402a84051a5d07360da95d5190206d4aea803d17be35220e3c1bf049634dc538895b0aae1554afb81b508f20ebca2381c71c9a123467041c788f206d41d6839d049607342aa87150aa6155c0e38dfd28a6330c6838dc51646581ca1784711bbe0bac2c1802503f20a542008d791cce169402d8239059e025439e41c788f206d41ce824b039a155438a85530aae12342408e7718f633bc51b9607285e11c40fc82eb0b0603bc012829508023334673805b059e02543a041bf836a053402a81bf1d46178c0da95d51a7906fe2ab8555049657dc71f814d00aa07440e681bf038e1c6467a8045096615dc6f98395049e34f46b6948f145e13f21cac1c703a207340df871919ea15dc6f98d3d07861c1c0df814d00aa1c6467a96370aae155412595f71c7e15dc1ca81c703a207346f98e050966590c740844d07761efc56f45778496053402a8251277615da38cc14d00aa590c74081b50b3a32c40e881cd037e071c24180f51a7a166cae68e050dd61d4c11887191be61a74a4186548e3306d40a680552c863a0424180f51a7a166c65895cd1c0a1d4c17882350e3235b23a9c8eb03691c66125871903a2073438a8295049e0efc17593bb1d160a6a27ec1b5046a22c21f4c2fd0eb50f0e11f8db2877f018412794d0836b0efc3ff81b4878351a401d9582877f38840a680550aaa13ac2538cdb091e386c07a847909e219fc12596131c1e21741e18e311cd2154c2ab8d3709fa348c1df83bb078207cc2cc803f177618fc42d87850e72172404683e915ed13f612596131c1e22942ab8555177210e412580710e0e06fc1f287f5107223149f48bae898316943c2444d8aaa154c2ab8aeb15ce113457443c3878615543a984eb1c410f0e0a680550f4a092e45f824b18c6053402a8555107e092c63a8a79029a01542aa8c47078657ec2538c5d11ce13a4309867f17a90f0e1258c4714f231d42cc84c1029a01542aa8c2b09d613c451e848f0cfe3174309863f10c21e44227823f1875092e53c84c1029a01542aa8035048622fc27e8a8508f2128c24784f10cfe0f0c12585992ad639a430983d71c712a16b0484fc917f053402a8555117e13f253ccd3d1862053402a8a790946582253ccd2307860f5c6944a71829a58f402a44c189fa34dc2604a3d829a0154246848318ea590c62e45e38902123474095fb19e913f627e83c30ffe178c71f4a378aaa154cb2344c183a207340df81c7188237cc2aa84eb029a015426084a31bc60f0c1eb8de6945f0b3c6eb49578cfe374431f48e798ea31742408c4689fb0f0c27e48cf86b60c72452c5550aae2f345de485d873a)) (q (ReplayFast.packedGroup 6 0x80c3d48bdd2ca61a0c340878705121b1c37f85d50f092d9636e856316c930f661e90c1219243141b790c6987b0e7c61e90592086417482a905b1f2a07d402d85a50c26164436980d712024ef4b20884d10a64114621c8110eae027c0df8b84987b0e7c61e85a520da41c4834836f20dd30f66268c4321c23e9c01d8c3c9887310c87290e31f46314e5648c47a78e2402621cc4d188e00ec6214c4d8b2a16648774c479f560dbc7d44c43987a3eac7d48c418da6594a61ec2050f1e1d5c3c3881103e6035c05281bf011a2e143c286131bb243ba5c2c56d0b92117427a84008f1355743af849109460bdc0b0824f04625b9c85f906720a6016c2d287888ebf1d7c86b4ae989ee158c2b28c4f26de115a3cbd37710225f9400684588f13436c2ca840f1f4200ec5ee8283050a2ff483a475f8f12058412796e72aba1e5c257875e8f2f439c0b08251049e0bdc3cb85c520ae011c2cf90e90b2a08c42dd82d70c161cdc3978bbb15d210fc295877b1f491b7606b803b0dba30ea5b2c0d7012a2d9461d4789adce430caae84972be20bdc0b0824f046243ac82b90e720d6166402d85a51d0a3e943c48b85040a2f743bd87870f1e0a0c0c387930eae42bc3ad8c3b059e433484b83292b6130ae369959f04051e5eaae8797008e335c24e81610b3e415c61581fd0b8a29c65308251187a50840f796f514e21cc49cc4c3d849e094461bca3d05d930ae87480cb046216545c2cfa52b6e41da3cbc0cb02c208c4aae8b8518561e5c2cc840f04061e1c3c5884f102230dc61e8fa92b6e41ea61ed3b1120241e261bc47903fa027cb05865d09ea03bc23497fd21c22404871479781960bdc0b0824f04625574b73904f2086016c2d29641208a07f40658231081e1e5c04f960b0bbe0a0c32e8c3704e930ee01d94169857058412790712dce43242d2805b20ba2e1406582f704625574877821320fa1e5c0fe82831856027cb0595b10cba30de23486c09857058411890ef20ba207c8694b8582c2093caae96e7092e128c3afc4070ebd0bde0b0824f04a25b9caae804705ee2e1461584b1080e42448238f971746421a615cc2b186e12ac8c284ab046230ec8fe8c3d0eb6487261ec2cf23da07fc07f8167024d30ee92287930f0e44642cc820500763f8261bcc2b186e12448464c37a126423c23c908b06de4242615ccd7096a42325c2c16105ee032c12782312dce55742048403170a12d48238f972122364c8434b85970a411c7cb90910782421a5c2c4790956127c323464f8cde5f0a17bd55d02c208c417b864f0806102461584ab096a2e12615d0471f2e42448438b118b9e3762327d089095648c20e8c64f03a10bde58882f697d34e0402e8082962305842e2843711a60944aae859f008e020c9d28b11175e2fa4281872f1776423492184b1096a4904369924497d317142dd88d30b1a1d148fe843f12892ebeaae859f092213c4a3b87030a06266a588c047010605842e2843711a60944aae859f2d8639d41c781ed0a062c4424884f1133651da588c26b21190bde21b88d302c20944aae859f05ee16ec58896c31cea0e3c9d281b70a06163484684b1093e4f9492092391366100427b92269623058412891fd0b8a16ec127859f008e2ba621b88d301064e9402f8ae905da1d143818afb8a061632574cbf12cda2fa44a242f782c2093c12896e72aba12a4ac384912126417c823958720fe421421b88d30462167c2e282f717e25b0c73a838f09e206e428189219336139217bc5992a060bdc3ad87930f0e080a0b0c16101111d7e861906b21d2433487590df0b4a07d45d74647a43a46142d28ae886e309c41b897ca8a0717d43054371962232da0f0d1fd226208cc8c9416182c22f344904161aa3a0084aae8bab02ce5b9c02f816d00ba01849c0801d0b3e59d40b0826b04f60a040f087330c16245ca65864706522074496969b092e5d020f0c4f1063a140c8534161aa3a0084aae8bab02ce5b9c02f816d04d605820b6d55d0b3e05b43af85c7092216a42724161aa3a01745d596751242018402f859f02c2171c18e84f10b520bb4a1090a682c3547402e80212aba2eac0b396750fb65b04030938100be5b9c2cf8071075a0dc40f081610b724f9413d8ae3081d07860f0864d0e5a59dc3054af1957a10e45614921975655740448af121b6248486b4af1aa3a0084aae8bab02ce09aa527d6530076409a526d12d23f208cc8c844cb899648c2490c4790952128c24890dd21b20dbc86a426598565b9ca8e805f0ebe01845d58071075a48c497c84cb04ca24841dd8aec92432eacb7392f92a3a018491884cb00e20eb41f283bb0fea2bc45268839124109965278af915f60f941328920986308e411f90f8985754740108bab2aba059c0444c13aa1e26625fed5b10d82582a5eac0392bce029a573d057229a4564573916a979b5ef45944bc58aee0b1a0b0c1610aa22bb25dec5db0801142e285858a97773a5421f96a48f6f16443db4bb98d7a14521b7c5910da60dbc4804339867209d25d7c5cf0742164430993bf27652eae2248088970f1ad40bb4b85a4863f8491392412232491401d8e6c96af0dec09f824a915b0e7c4564b2381ea060c3b0c0390c221d8408f4af78b2223ea577c2cf05692ba69219239244e46149208ae924890f0604a83c095d7447c889911d21e2) (q (ReplayFast.packedGroup 6 0x2592363c59f021e12ec18e86a30b72140c2c684670802103a341c7110a2914d62e385a708ab216418e40d581aa08c4ab382f703c10f86aae859f12b61ccc28181d085ef5b9ca8e805f02da559c02e9381003a2eacaae804700e20eb42518491081e05842bd85a9080227bc36095b104f62c6c59083e116490766894918d046647d206ac1d9080e033406a85352aba100c1f38479179a0bdc8968ff508aa05e401f8289001a564217bcbcd1652296494d851f05ed17ae51e84e48a6b557406680d503b2100c203827b2c1628f429a862f021e5b9c2e285eb0382142427281a88bd7557429a81d9080e09ecb05859f0bbe2ccc9f285bb0b1914d6aae8479019a03540ec8403080e54740b080210112032c2dc8baf1ff24aac57b92a885ef44b494d8ff5253a0a240c186d30f1e20b429a41d983b20354066810f05ee44ac8998faf151a44d401c8417812a173cabc42f785ee0a243c5884f0f1e1d5c01f8417255e3ff404a93a6882f16642e785eb16221b4c7fd42f785121e2c427929112024a4a144c5992d91076606a9567019a5574b7384970812128c0ec828924fe44a47f98ba325110a2694792ab1ff2105c1f788010f22231c89841d9a3224a347fa9281253a22b494b41cd812a173c2c881cc81ab559c066955d08f2167c06a8403080e0a2424e82f70b760764340827b17991a06b058ae30d824f94ad881c327010766203840307ce07647fa912d253a4a5c0c185d581ea579222ac1d91fea44b494e81832bc90bdeaae849d008e101cab396e72a3a007402e805f270205b40b0857b0b5210044f786c12b6209ec5548a9f15462a9c4508a9a851344dc94f92b124063ffc95980d70437060c0bfc5950ef50586a8e8021003a101c201955d0b3e256c399860b2d36245c9f296c101110356066955d08f25b9c02380d502c205fc66b849d251e44c47fc8095007e086c95292af01ea060c30897cc8437025401f81f30b2a173c56487870f1e4ddc3ab97e50152060c94391952546016c2d2845482ff44dc94a92b1007e3ffc95980951592060cac84161895e102494f40d5aaba0354257913725663ffc588929481ab011c06a920319ae47f206ac04701aa4a5466b928e81ab0334aae84792dce011c06a8cd7093a05848949283250e3fcc01f80f5012a035c05286110e9d058620b8ff916ca44c206ad28b226e086c7ff40cd808e55740b08251019a03540bf421b882e2d920bfc17f215a335c853417f895612d495640d5819a0584127825104625574b73807102fe0a2417b821b08f2102406a90f32252412c899913503ea169424f856f225d035606a8f99162242aa06ac4790956127c95581f316223f0c7f98ff701aa3fea17bd0a109564a3a144c4030437428c255821483b34a6c201929082ff03340b08251046255740bf81d9043612c420390a0843742a425592a883b307648258f9918a642aa0ecc4ab22623fe462992aa82ff03340b082512aba05fc82584ab226105fe0b0823105ee166436e80cd04a205fcac38f9882ff058411882f70b321b7406682511ff103e69bb87912fca000c10240cd843603e4aae80cd096a12ac0b0823102fe207c9a0417f843603e4aae80cd093e12c42558161049e08c423c96e705121754588809500761664102878f0eae029405481d9267a05fc99b8599040a1e34424878710224ddc309965309ee18fc39086c708ae0fb474b841a8bab166410190390f16213c3c38599074207cc2e785eb0da63f2c81885a52c750a261448599202a30ac80942898b320f9c01d8095040a1e1c9bb96ab2fca4c0a10dd55d019a127c25884ab08f25b9c10d85d505124c0497f836f2605175607c821b2aba033424f84b10956058411884790baa100c995932126521b4c52745d5aaba11e498c931b26221b4cb29803b05a106d60da82d18b32407c810901b0da62294aaf8aa4836b166401d82052ada1e343c586131092213c98981b526290a261cf80f9043616640f9955d019a127c25884ab05ee0584127823108f2039416885d526324c4472991a5203a184c02d85a50076035c14445d58b32080c3c387930baa46d48f095ee8bab582c36095b1050657bc8da42d1914a31243c3878b0b9217443c9884f120246cc98c91df2bde027cb0582830d8209d210dd55d019a127c25a84ab267203e4aae80cd096a12ac17b8161049e08c423c931d236e100c81d932d2682035c56482130f0e1e3c8f18c431bb103e6aae80cd096a12ac8bb955d019a12ac25891732aba0334255849f22d6557423c80cd09560dbc8ba40d58b4a15ba066c2f702c2093c118955d2dce011c2ea84090806033482c904f2086414482d839f00b6169406a905d19ae415a06ac5cf03ea11e4369887b0ade16449de884d20aa183430a87932092086c0858d84819b11e406690cf21a23e7c2ca8ac90f1a1e2c424884f01aa434c36988f681ab335c86640cd88f2033406a8fab19ae3e9206ac0f90b2a035462640f9807608143c5884f276643bc06accd721d103361d0859904061e1c3c7878d0f161e4c9bb88110eae21244278681007602544098c3b0152033406a93b321da431c8378cfb02fe016c3ad845305a20b3c3bf80f909ee184c552845707da1b34363841a8d033e9c9b08fa88bab5b9caae847902c208c412782f70ebe12a425184910f1230f420742899a16) (ReplayFast.packedGroup 6 0x28b21c7cebf1fe20f5c7f940c9813603221b8d4ef09e10d86251840e83531f34a28416b82a243a20b4c22d02d2244c0e9416197e210e44d3413d9276113208fc48919b9035607f802c819b07ac0b5819e81471cb402fc6b10dd9002e0b085c50015015635e8bbc8023160c162400b82c208c402e80d505e2559c06696e70b3e0d84469800b1cea1cdcb6193a50376015448b860b086e1024201805f027a0ca41a986552aba11e402380a30922004202fc59f01aa0bc402e81610b76234c005873700aa245c30584030b1a5b0c0f68e750bc21acc35f836a80ab0354178800b2d8606e40db80cd021e559c02e8361274a1cdcaae83792dce160cb44811f27ca1004207860700aa1c643a081a88017559c06a8361008e2fa4066810f2ace035402e816106c2234c2dd82f12aba167c023814f0812100c30393a50106508402f801f29de5a4c173874509e21c2c2c685e110f209b423b8329001612ea0a7d56701aa0d841788047274a053ca10436185e211247138a61186e508217bd1132236445c5918fac85a3491c9158fe5164648f20e6d235222a48cc7ee8ac9030606d6065878e82fb0f1c2894171837a073c074416d8b8a50820b0d55d02e2128c5d5951d2dce017c0b6816082e3035417880891c4e54740108bab2ace011c1f085a913de06d208fc40703990176aae96e700ba047c21b849102fa547402f85eb02e2058620784f10b720582132c40f013e09ea0bec047023e10dcaae85c500ba1244b73817d010f17ac278405d82e2047c21b955d0b3e021c02e80890b76103c13d960b08ce2b8a02ec08702e2047c21b955d008e2ccc207805d00fa09ecb05809f17410176599811f086e011c06a82f12ace54741f0951900ba16a449c9675036b16e4439408782e25574066810f023e03542cf8047010e01740da42018d7a143a0dac171023e10dcab3955d0b3e103c13d86812c16169c360829d2b61021e21b84bb010e020c2e28b3314e105f602f86fe82e305c4aae80cd2ace035408f84af092e128c203823108f25b9c087817d036a552c1008787103e31243c9931125ea469480e931d0ada03d43ad8cb305fa342a100d03917224c6a0dacae722e905f67f0922722322e8c921417181aa0bc4023951d003a559c599811f086e557425183e10b5224e42d385b910b221ca0a7c8d3122630da099c8592841047e06a82f12ace0334087955d0b3e011c13d82811666047c20184072c1628f404f8939029e04cc25484910d820bdcad88171161a1c34316860282e305c4aa493e5039208820a7c32929e504ce13d811f2c16101c5999567019a043caae859f008e04cc24e86810d82169cad8829d161a0724aa44133823e100c2cf827b147a582caae80d505e2011c04f9567166624e4ad985df080e0a04066810f0976119c28484690a0e2b8c01685a70c761554586838f2b620d5c13285bd2841047e140827b01aa559c066955d08f25b9c02381cd081e2eac11880a32be212444ab80118f0a004498c818301961e3c42f954b2242457c6f0915c819700e43b387572da5004601c83a1012a047c8b982010f1e1d5c61d80cb002203cc931401183e605f4008411f812a00e40c180a90eaa1d5c3b2878f023e552c0799122814755740e68479008e028c2548133029e00e43c1917122da455c8b78183082d053e1689033206a40c43638fb8826755740e680a3095211e4023813305a2053c0da878710b6552c7df95e31f8106d627b80f50f262044bfe962d1b923f3480b8fed0c1a1d6c1948360829f0e8c81f8fbd207a404c7e58613007e1694499413381ea0e8caae8479008e00e409982010f0e1e3c3c987670eae594408f8183029e025461d96b1019605f60268082829f4c7c97b91a707d206d2099c0390266456c8af915d03061d7a099c03901ea0e8c04a8b2322f645e48a790fd0c2616442e781328147557423c80470ac600fc100878f0ece1dfc1d180f5023e053c051818326020dc498c414f807e08043c7876701ea59440a7811f0f0e20449bb82d1206e40e48088cab2b4213dcb0b817d0d9e1b2420d84588eff00fc100878b109e1e0c168877f20651e0e01f82010f16213c3c787570ece5b4c0c1931326761dfe2ca93b28ac745ac7dd90fb229a20b43c185630efd20b62b6877f8efe45648b98801189d1e0e2d281f50f0645642e791748f070e8c3bf8782839b11e425784970812128c8138039265a20b48ac916721f2452c8b083a1039920b641680f5007220c42cc88690c261e1c3c688fd1a161e4c97c83e9235520b699291a9261248bc2e782391bb11e260bb81d28eff00e43b487590f225b4c100877e8f0b40ec80e903720721b1c7dd42d19f6a0b448118cd720391dfe0c191728ebf164451f46ff94c2020a1b8c09500b65ac206ac0d504a22eaca8e805d06e21bfcb3a955d0042059cab3938100be00743bf8251062a0c4c18e827b0ce21a8c9f3884b0ebd1dfe14083708ebf094418983672e5e09ea37fd69901a91b3636c86d726651b1e36989b8856326741588bb68a6b0a841528b6886e3035412880892dce0354128951d00be05b4646859f01aa0944a8e805d175603a40f783152aba00840b3801d019a1b1c53a84970a6a1a8c2cf956704a2547418a8bab00ba4e0400e8371004203342dc85030c161634496815506260db415e8fe11ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c405c813d01764eec53096350e264884177948305910566224813d046202e4023872f14c2056430540478892011c07340e98b62264a023c20b0c0e02e41058705067e5bd40f787b504624a9c9dd9519027a1c4c2fd922124fa17e40aa837d14c25b0407482ef0aae24a402394831b3e0b241a8840d08265a6c658853709fe4234bcd8ad0867f11241058231017204f45308159863a0562105c20b2d990cf65908f1304663c02124c66714ed082e22484cb077e52b41048231027a318c03880b91a122164305950706021f6c38f95192776520cbe594592c0609cc02296c1082614641058cb1017a09243ce879b10761f54a3f8389168d082e2ce8c630e761c3c19f8345041611e45d48ba10679132e224813d10b228f41188b7901710cf690995d522310c6e27884f3092a3292105cb4127c60cf20eccb4714065f1c5ac413d8892039c11887330c164f3c1c19221017219c4a3686a503b102e609e8231199e04f405c823113f62cbc5a48b4716a60cba09ec4490e6608c4583813d2dea07bc35294b303b32f34265413d84622c1ca2f80b913f62c2c59782f904162d4c09e831b0d4a293478480bd27f6076400583d523150c6e11884cb1e222d1c05e843919e904f68bf86a5230903364708afa817308c469180b9027a0c6c21b84472f96160414f80cd295a517c5cc94590d6e1674a2a83452dfe346a2c0cd230b0e33ec59a8b5f00f2389218dc0b906361cbc0f0431b817208c41c0813d0636348c6cd91fd0817520c2c082578e5e13cca838a3d0c7652bc42e413d889204f2066cd23019a1cac58a413d81721cbc09e81e182aa182a09ec231160e348c1c080b90626078434985bf149a16e46cd8a810aa64a9c09e85f9179902e622482310702095c18d80b91a4634a44f989d328be4d4c46f93fb09e25f2c2d694592f765d3c2cf8a3d2eaa1394205977d0801274e14f83810462274a52bcf47048244c24e9cb83162e274c52b4d2984ae02e44368d1a84af11241188b0728be02e4691838104ae27ce4f98d2301720e046948b5510d934a61c0836d23e12c1e6fa943093e708c41c0831284af0a7c12b8b8291bf08c40cec73b28b102e622480b8819b2c5458389f300f25c9a05cc0cd068a07ac11888df038602e40ce80e6819b0e046918b292dfe4f8c21b8519019a237c1b2934a819b08c49f1851911be02e4066943701cd348e17f82f313ed346e5018b5f166a1614104820b28be2c520b3c44902cd2cee1a58b3a9a2f1c646ba4b3d868e2cf2689c93d28aa341e34d80530785340635a824a99f7280c4fe84390b0d33d69fd8b3e90db21b45b047298e521c945b14cef80aa1c1a527c70b149d339e3a58ce7047a08d46164ceb8c42245a674c3d92275339e3a58c3f046e3462180c30116920bfc502430186025b82670c209045214be3a5852e99bb5a8466e46af8b6e16ac35783d099bb16dca9f83ca96a75c244fd433d96c2280c5af8b53067a299266dce0316e92d065a38b4913f62d2c2ad8b408d0707143414b2388fe2c8a66ac4730879083e10782168297052c0e9419da86e06725f2cae505f22f92669c7190ca5333e39b83192de933360208f94999302b418283011429330e2fd9220997b24ec5ab4cb3a22a460c11a91f895272204791451b8a362a4a658c02b09e132ae2548656995300cc6f24c9bad1a458a648cf1b07b64732646c1ef28f132065ba84f098c7318c0054c7ba8660f2c00984e726bd31d6024935f0962103a637d2eb07aa4c0a631d48d01092abe1be858d0a0e15dcbcc48a195822adc5578ac311422af262ece4316e9314e2d4867c989f0074a194c43af7609ba4bcc26f04da15ec4bc4c3d9dde44441eb910e85ef0bdc8234c2ba462484c1ea921c971330145d38b8897eb01048234be988f2178c5a14be1947a0baa5cec59517392ed633d84f0975f141c1754bab83920b7c14e4a9f8b7e1ccc2dc8695153d2e8605e948505292e6613997d10b5a5eea54fc44d153d2e46a7c938096d3123c2094a8b891a2a2a3afc75f01591b2638c86c889b3136412545e18bc21632590c241047643f257bc2512d99268e2cb859b134645f2573c59d0e321952568c4bd087a2862553c7190c4612f254fc3af06c917be76585ef202129d630f864e8d771c4c38286a6875f0dec12583af0d7529c638b81cb09c5293e2f0899a948f4c0c1ec8f8a947f49dc94c83db1e8d26e638589b893df49ec7a583d7251104363e6810c937b450c1ea914c934f17744d349b98bc2141a37fc4f10dfe13ca0a5c01d0295269e198826e92cb188ca1c495b87f24de2071c1bd039e038a499c87507a123f612282391e2123de48c8226918f50444cc48ad8e160cb4175487980ca08b2425c4cf17c50bd617a893e905b17ec14183ab06fe1ccc49d824a85eb0bd44b0478585ea2b4208fc59b023d1e0e170824a8d771aec2c64677976a19dc2c6477f943e1d7e17e8b948e8b2e6417e8a228dff134425f46f188f23b0c3d2843c87c32f841f08bf48d9f26f428d851d13851b2631184be8d8f2b3c208416b82d63e2a2edc6bd0de1158e27f960a8a77582c29d841282130424a1c4515948e1032287c48d09164ba2284c5af079d141e33c86750b190f1e35e83c70a29119e2ed824a88b35064b94441b9a724baa0a5c0250295105e31486c287d3048437943e185fa) (ReplayFast.packedGroup 6 0x10c44d48d994e219da46bc2ff05e628aa466d26b2a09143681b818121cd0d461a883888a0b143428248cb8ee22b4a282c50508211bdea498acf0ded11462bd857308a113b627693af16d6329245fc407248122ce01e8ccc913700ec01f8f9a91070b6caea83b1223e56f4884486da112122c91b4515882602d428a4563881a158c209483b88f64ce23edc7db15ba5bfc57947db95aa2b741a48af48fab558c31f861323d51f369229213090e49023deca5515fe2c0c3b88ad88f6b180c14e47b19fb600e484147a1a9fa24aa3cfd1fb1fae47dc8ff8b2320fd038628380e08f3b005ca25479b808e02223c2c47919a91ca63d8936d0ba51c7618695be86972964596834b16391c3e2be8a368df31ccc5ab465d890a32a22f9c3031c490f8e21f83e28bd7553c58645e18ae626da2c0c30319f1157601e94a08aaf160c3de42218752088211ac3a91105056611a8158827b18a409e41dd83ba4e7a042c085001505ce0b98a848a5f082429745238a9e534a229c3a108a5145e1bf871c89af00ec15444cb869652d225bc0f3221111b697492ed091642e2231c46325d5076646981d888c7450c8ce8213239911462c18a2e8893490c90991c10f3e3f821afc43f06bd0b6e90c91e7221e236484140b5881a100402ec5370825011e2248a6105b601743388047016a16fc1778a7901cd111e1208f78877f0bac41a891285cf2ebc0fd82e685b75b34224804714c2017451e82eb016a0bbc6618454808f112402340b784f6037c13a4047808e07fc02e80b70e66182c2df8917057a17d46fa80b501ce09eca8c8274851708fc79642699e86090489640b7889202da06fc45104f502de05b8e27016a01740238a6101ce28f41768cc3077e58d4a4b828b26e502de05a805d06fa011c16e82d905b60c74a2f873703de502c1a782690c0e092cb4280df016d09a602384b704f5053e27887cd194902d657b80b481c320d449c40b580ba02d4070410d8a2e125c5dc40bb86ae4dfc471407fa4f24a1c1eb8f4880fb49dc7a383d725090176b6680bb0b8216ec2658047166609ec02e84f100fa5b6c03f844914c217aa03fc4f109e61f34231865d04d2163203ec4f109e6011c13d82811666093ca2f85c10b76242c9fd844715c656c404f84d709aa133ca8396c10652197431684ad0219017602380bb04f62ccc2dd807d2db6017422484cb029e389ca1094fe80fb01fc03e85c10b76242c9fd844715c6027c1e88a3d0cba11b40f543e18df20f82265c5c501750e0e1ab8274852b01e47a34171a3e23cec11d918881775b3402380bb050103aea0b8bc9276502ee0a78e2702e221cc2248a6101d6545c02388bf02e22ccc14a945f029e1ccc2df83830c165b9c05d869b04f656c4b05832909fe24b205dd733114202ec615823f137908d63a582350472344225bca610aba182a0b8c17101d7011c02e80eb18c505c6023827b029e112445f95172a0e12dc0b896e72c1614dc27994fe896f011c13d829528be545cad883290bbe027c22488bf029e2ccc39985bf197a0e0c93e969b09fe24b434d94fe82b305643a5417182e252f49fd85f9017a16ac9dd910b23e6171c25b859d17d25752205cac32dfe2aea1c4cbe514610d463c289f0865f0a143d043018586542c162414f95ee053a0f5c90d09c1076648b85e0834b027413a4167919a55420a7c3190892053a05bc04704f6069405b93e680df2434267806e829f053c95380e6829f039c07580472776546402e869d0b7e1a5465b870d122e103445f969b09fe0c4c3168be7050103ae3998382808f1c3c713879b2dfa011a066c121049502d610e945e808f11243cd85570b8216ec023872f0e1e182c1c1815523f247f439780cd2e4a13ca023c70f1c4e011c05a945f1a1203ac0a7821d1555053e05a8d090e1e389c075890f0b022d541a840eb889237d405ac79b0e1e389c05a890f01c311240738a61077e30da05ac79b08921c3c71384cb01d61f6c2c0814f168e2d245a58b0b167e29741c48beb016a17cc295929901c25abc94d83b91961053e3878e270f36132c075804711d211240a78bcd253213cc0b381d90cf60524652802b120a125494d912d24e6574c85141d98e1e1124713879b099603ac2c0832f01cd059e38797132dce094a0a7c72909e239fc94c928507120f6418081d881d711243878e2703d603ac073814f00e20efca7f84f309e2059ca7788e10815132e3cd870f1c4e242cbdc935107ce16042658b4716922d2c52e8b450d161aa4411852289971c3c9fd844909961e7407344cba7f6011c3cd870f1c4e5ee447485812b46094c197ca6700e20cbc265835081d750ccb7380ea8f3b0efca778a68865f38941978b4681c32d1c597832b1691037e07080df03a51e6e02385c5153919de33b824a8e5724f427e470f8892155c12880e68b03280c4fd8a072f1e27422abc0471539132e52d8b388817235c44d88ed2f2223721c4c439167e2d3cbc78a5e86a32d1c5af8b350602393a19fc20b22163bcc11d90f2860321b45a342578bf63b62105c8b31196090411f8f0882b3366c1198d18827b0cb416240bb949a30c465940478892011a05cca5723f9011e11880bb008e05640aa85fb0bee04f405c837d041607ec6468301063a47f4a418256841708c4205824882b358d402340bb889205643da804706a6)) (q (ReplayFast.packedGroup 6 0x1cdc1a78253074928fe797921f07ae48523dec07513b10e963de83a49223094c488496b9d720a1475d49619dc612347c6495d9eba0344804491188c20a543dec4f129de0bea331cf9701a642222c3c9632dfe25a2289c5c9167d11865548663169e13c4a7784f308f225ac2218437068a1ef4023833f04a609ecbe589610b0e5bcc4ae8405013e582cbbe846104ea4e04baf81c303922444289495d947e25724b0c96303d225824b5caa9068a1ef402387790826146419f8253157525864b1896b2e02258255dce9912c52aa61408662947f28fc8938a5724e128fe2c9803707622f7c3f38ea92255198e129866293f725044c0897f065625ca4aecf3d1d7e5b547a046638cc61ef4023819d09e613c4be589df08f253bc79e8f4b1d7e3c7c4ae803d2b8a27ec5ef84432fa202fc57d84610801198e0238779130225044bf84130a325894331866512f653bc4b9495d95762aa421f895c8f7b39d45a98b4f147e1cdc21b93e903764e049c3825327d207b40dc81d52f960d3c1ae833f04f6246c56182550bae00743de841128665c1c32f975496a728fc5a784f129de10dc1298b52865f03441974b53808e0cfc55d4b4f84a6067251fc737008e4e1451f84f308f2094c19f843b24e623ac8964b41a3e63c7c1ed91f8967f00f44ee4b338ba22772597c413016a123c63043e1928a10fc1f04abb93be2fb22c3cac311d2161c55d4303815a2ecc1818a1e88d311a4b564b218a4a305a586c5df013e015433b4a518a56294252ac53f0de524fe32486510b1920fe590893e8f431654ace820688df188c23747858b3e5162145c5fb0f41067614a819d0b72295451b819d0e660a54029828b0f0a20fc3b186bb0e0e182caac84371cbe39d46d8834f04f6095457fcac3158e29243b88ab8907f16fc46985b90e6620fc2fd85f5122e0744310935f0736005448d9558907f16fc469883e8f0b28dc145819d11a61ccc14a87850ec61aec35387070db61784399866f14e91e160ce85bf15fe181c2fc878517c6476257fc295033a234c02985bf107f16e441f827a94eb4e1c4504a5f94be08e41228f0a94bf3c8c11e9180946f06742dc8295146e295653a860714aa297a53ac5bf11a616e43998df5147a182ca18979919d61a9a52fc73311a61d8c35387070db62bfc1144a558c0e08243a585bf11a616e4399868f10c21c6434b86f9089a1ab44988a5d292a06ec0e496c31a3e1314a769702946f067439988d3052a014c8fe8f47255644c451b86071ff209ec62f8a5f0bbe4a3a51bd1fd1e8e464c11d804725324e1421d48fd991e37a46fb8d9b1a32317c61f478591a616e4399860b270a29d448b419d852a5f2c0ce88e9070239d439b834f074a51642d6858f0b3e02e417d878514e65c7447e828318b20aa247ec22b003a246a3c2d713294616dc52a8a37275d0e96a41829511d2397ca3d88fd051616a42e3859f05f653bc1d2962926fe1e1425e8abe833b067414a852900a647f439d8f472556464c89885c7006a013c2ca85a30b562f74942828317620f6494c86090c763fe41408b0d27cd170e2e192b49643279c15189e0962f110c53b4b0d98be027c94748fd91d256fc17d428b91fa0a2a583c23f048a3bea581c12312552bfe13186ac95f747dc8c7823b1e8118f6a42863c95ef17ec2f54af58b3e354256cc595188e081256ac3d11cfe019c6c64a578b9e236a179c2f32ab1235eb3d8e7e86df11f41b743c3a98208120bbc01f02ed0e262598a5707850d461c488d706a12b4e2ee86c294ef5c4c53b4ad183fa20fa555c4432d1d297e39985bf0b721b6c353883f907e1a5a0eec5f103b90a2e8fe8f2d047a4612013d1fd004e423205cc0b9051602e41228a5e950b13dc39440c588660314a684a81a22a3ca412191f88a5314a419f820b2e991de6a11877923f129fe383943094f318ec2c645078a0e0bb253bd4ef07965a842d982ec94e319bc1e846ad8b5a1ab2534cc75081905de00e81771231299e28382e894c300549af4a11af3250c2321c5d90bba0f0a31ed74f09c50bfe32185650c790be629b8c5a85e70be450a82f314210be617f82f91719297e796824322312976a68801f1c15296e9a9974f2e651a5e34b868f089a1c646824a4d8a4a271214aca9d13ea293414a4a578c3a1b7c6824a55a73a4d4c26e84df0b6a5d3a526c04713be0a2e1458efe946f255ca494a319e921b4c7a5492993ea01e454e452793ea2dec54e44db894e136a28dc12f0a4e146a441c6c1125114562b085148c33060c065453ba2d6186489141998a7610320c9c1990326074a16dc2db110657545fa4a2f8dc218ea515c6bd0a2526e638989b8944715c4a3842fb815a0bec0568ab705fa278a4fdd3812b89244e48989e691cb2adc56189e3027227cc47297c114fd27ce51189d50ee2284a17dc30505f527c6594978113e9274e1ad81a293a3068c52c48e384f6238c14049b781be0d9a49ccb1f13ea0bfc54e478986f20e2c1a787888abb15748dc4929ad5a0d9a489d6ff13d9243613d828106ae56c2398c7311a01175e65f834f2b61119e2eb84669217529c20048fb891623ea476c4ff08e11ec63d88041007a3e5a474ccc913c62aec18180ac91c7097c1b348e1a72e02123e5c0ff0f95237e39a953691bb037c16442fb85f62842441cb8f11050b4616890909137) (q (ReplayFast.packedGroup 6 0x28b60f48be9145926ae4d589ad0a3a26c250cc97f2c4a26022f8c5f10d150a8e5a282a31625220654988811dea08cc7854465804a11940f54909978e28645e1890917592ec610e94e096832d045e24b8fa45a492427b923e96b7121c23d923e8533525443c829891b3266c5c788d8960f152c2a7855117f52a065408269960e09a25accf7f205a034491b495d92ba484a0d2c9912481052e13a81a50136052a4c8cf8901a240da29ac535210126164af8991053e261254cc0d11f411bf65ac86fd176128d65b982a3176d228e91d848124911ed614780c88e631b5451a466d8cda5c6a26dc69b114503f607e84da8a730ea43da44698a7211a22b7c3790e6111762599704852717641494007806a00c401b8fb100e24d247db8af5096a3f0424f8fb90c2611e400284031f6a12c47de84f708ba205c00180071f7e15bc2b487fd07e103560ff80d48de31c0c37846818b3a1a020b4c1fb02d101be009806e8c8b1cd43224a4f8e26293a086c6bd02192a562d58c7a950f107c689456f88fa15ba458c59d116107de01881f6946b164473c452386ea148a4dec9bd22c5146e543851b146929965b08b5b0a4a2992548c06d04a527164e28a95153214745484337866e402a5f9cf011e0a121c77a4bed965a29642958b2897d70494091802c938b2714295851f18351bf606c80d71d990a4e14986fc8ceb15f433a979897d3079c4c84be79e9a3cf42408f4489b3126c26c492b9256122c23e90d485230a44a68486d90da48ca5f2d761033d2f8e5f18039007e3eda5f1d05300763e825e6c92b2646121486c4bb19e5e034c7f14bafa476423c242924892574374993847f26611b3e873933f090a4cd210fc21f125514863678520975324ac1174ba7a6524cb423e9320974b09443cd4b7d96fa2e9c5f94a6f892a29ba5d0c195031e15525ccc0172ed92e3e31384dc970f2adc21947a9a05245943d491da9707446c475921496830dec161429784c20a5a4adc02d156e256a590d2232e1e3cca553c3d7229d275679b925307ae49624dfc03500f515c60298aa6879b2dd466e4235a92615c2061d6f90186031c1e6416f846a05bc14b457196825c4c2b89756932f034cadb45498a9226720c3c23b04663bea0c2c185030e3e821e9c26b2c520f4a463c997118e250a3e0ca6d13aa1f0453d4297904a0a5a290c521137d27165908c1c8a43273429089c494272e2c50987c117492de65a085b696b348cc81480d11ef5136631184d896af4fd414e4b55a422486423e9214960704945814b53951e4d525a7c0d11f812d06a499713046a5b5c14b430f845e0c3c1154b3f904a0a6a25cd34d27aa12e257dc6d72ca52aee29589ce956f03046514a9798b21664103955f1a1d2a3e0cb819103a5297e00a957489b3337c28084d914e128be89f9199046e3d624e1c9a913860d344a9483b907628bc52f4a718c4650fa297c52f2689297ebd29148907745ecbd091448a5f20ec243852e907720ec9764a35952e14845474a2f890e11ec8b84933807a3eda297c47d25c1089e114852f0d6e08243a58229044e23dc297801d003e2e1a195c0ad16522c6c19589f4922b173c3d049139c0e02b2472c0d12ec5229695089008d0b1c9cb7287270d09228e2568d74909728bc63443a58e5e0e923dfd7230bd11eee04d89148e3b17a49e388a48cdb19b46748ef48cdb0f541ed8ef68bc303fc39e4587a7523fe221dc43b09023ddc1ea8f64887724447bf43e983ca5c021d2c8d307d10e6e09093ca867f13443df433781a23d7a11cc66d14e1067609c8e3482e30cdc569413d874a1ccc02385c50b7204f41be839b02ea19c438e94ef038206e40e4814112664e040b385f90c0e05c40ce823921010676023833f08761eea0b8c3a5027a0df41cd867102ea05040b386070b7206e40e094ef1266264a0b3c73311a61be439e413d874a1714023813d06f20dfc67382f32102366a09ec3a50b8a04f41798167068a011c0b885f90c0e0cfc21d89131e8601d42c34171874a171409e82f302ce0d14399860b086e0cfc205413d874a171439993e903da07540b38a5f0b7e16e433f804711a60674349813d0a52257c0b886070df21134265cac715722b0c45d88bd03ba29220b8c381008e234c3059385122e05549f0843b0c1a0d3c9fc89e300ea3d647bf8f7d1e1e3bec02182a92ada2b1c55c8a491b5a0a1424684ca827b0e942e2819d02e21ccc9f481ed02ce297c02385e10c0e17b409e852913c6257c03a8f071e3a0b3c55b45e18b8a0674399860b270a264cb4b8be3109609ac27388a30a522afa0b8c3a50e664fa40f681670b7e16e42e2804711a606743498171086e181c37c844d06d60cfc4f1895f00ea3cf413d8ef304aa2394aea4171874a1ccc2e28047270a0cfc21d97db1e85059e1d285c51cea0bcc2df85b90e66011c469819d0d262aec57d84370c0e1be4226833f153a4204a7093810bc25d7c0e181bb039224c43a084eb02e228d40b34afb9cea17140238df50a52420255dc5c5033a1a4c73a82f314be16fc2dc804711a648048f88f1f24061b545a08607089a5f645634a5f8b8a1a6c0ce42f585ea258a0b8cfef1e7605c406885868473264c52f824504723c3c1ea8f0c9553173c6b9491187aa3da2230c5d10f410e9612983a508c221cca7784f103390e9648884611cea) (ReplayFast.packedGroup 6 0x41f42e68cbf1f560a0406b83450ef652fc2204085808e002c0428231049e094482e94e120e242b48778c4d04061e2c427878701da424c82e859504264ecc2f3907d21a615b42e483f9197e56c405b831f15de002251ac047146a093c0444a35808e1824303909321de2d2c85e8a35219241c404485a500b6340c11882510b76170482e90ad089e339c3c390d30f261d6cb0082cf20fa00242bb8ae29697110c0054a35a1de424c05e8c9720ba093c8698ce720e1178e2fc85e286bf2d2c58c835f130519ce51a899c8bb719cc2ed4d5399a2120c6d74d4fa41e352647591149a7b54bc609419f838606ec0cf4d3997d613ca627cc4f00a906161a2818513a134de34d8ae69a5f12b4b754d2983920bac43c4d23a5de3e3c1eb9306949b14ac52641f983f2570268dd21308f648e2689c7330d4d342624088ea9a0b08c43cd88c09a031a7418b4cfb8d36014a67cd5b504e933ae023853499d3011c4cc442f8b3a187c48b409b81361162216c0c32a090a4e2168293085d2c967d78ebf04823f5a57cc40722e502be0568b29015e2c9245ac8b5149122be39a830d115d2a963099654815351a43c787570f0e4ddc01d85cf012a0fc4a6280a909ea58e231fc5ad0a510c26166830882bf184c07a876510922a9408e863f0e4205440af452da8b204f20abc599006a090c102400999d23ce4296925f15f2055c0044ce9801214b4023804519d2495c53ec00b0bf229f4469804517322e1a674c009008e0114296925f07aa29f492d40098a5a497c674847900123ce4aae9257212a499460f83d524b50026296925f15f200248c39125046e4264296925f19d649747f680d319e933ae0049187224a08dc2968ceb24bd33a667491ee99d7101c7f6926924ce034c10d4ce98012461c892823319d223ac92b4ce999d642646748047291133a60049187224a08cc296925f1e720364674925d1fda33d661d87570f1e552a674c009230e44941198fed24d22b24674878e99d74494675859524d133ae892852d24be496c8f78009230e08cc1ea9257213200fc102878f07b23ce4005980519d3101c7f6861924cd14b629691ee99cf1654af4825c8a5b14b49344bcd808a4d72296d1250012461c673925704ba1e2c427878f0fca1d5c3c39375046623ac67484051fda499c0b28bcd0912470c9309265213207f404f85e91bba1b64296924f014e034479c804514162e849ae4ce999ce495c8928009230e09743c5884f0b364ecc92e4ce78012461c8928233080610247f6926924ba499c66fcac90b2a173c04a875d0f0e162c9bb9514801347bc7f68cdd00123ce266ec24f0f35002693480d1224a090401a859518be57cc3bd925d0f1e1e2c0bc874d0eae1f943d680a5001201ec66f924d049a337414182aa99bf449401a81512132022c23c886302ae495a66ec5b724b60f5c1ec92570806497a0abcaf509564992042c157010933560c1875c999f17442e791d6999b4dfc5ba4301a6fe32941804cc98f3a2d0265ec9192f19067658d8b2d165225c40ce89f49793167434d84a514f22032595c09526f62f245954cb38c06532a344c6892e5529e637286df0e3229e25f2c04728b22d6e044813c878716541e14b5597ca068a59bc8b307612c1659b83b091472d545ad88a28abb48047eb855d23e520f653b8ca48ebb00ecacd96ca8a4f00ec01a8ebc88b353d4149824a827755dc5e48e48815f1c9c4fa867f0276011c4b8854b13ea10fc03a953508b21d744f882f10a4e5bf441e951b160a29641bb80af2a7132a6022976e99470daca8d83648a1b068c2868a58991f1674125812119a532369ea86c129e52a7e4698a9e98f75384baf49379102061c1ed83d50cda24dc4c94187830e4faa631c073060a5f02630c79b1e59316e045908c8e471c9c3918b62988f1a941244835906a0ba4310858c9167226c4594c3f8a8a0d8a3e6c0930f9930de24688ea87e70b3c1f94c31adfa2fa2615c809082530764f98a1e97f75e5c5014bf5a3e623ac8854be9a4ee23ac8984b45a3e6442c8ff9203090e23aa3e6c5a51689186e0448294860f16ac18345b1974a484c88c80530b6223ac50d847914e6186c92287cd090248e4304860709b1186e34e861b1ae916c6909911900a608c41248d8f248a2fa4aea8481143629cc91c85b10c1213625f4d21322321f34aea4bcd88f631da572c6370d125e52525c24b05ba1ffa4d2c69b1161232e4ba89731302393c4a04585934a26c44e78585129d1e0e52588cb15c91816a7086050f050f362db83cc978f151437a4aad8e062ab25e2c4a709561042136c27104da1774b714b5d8bba09c2286cbc516ba14325e2d0af2006060c961436186c21032495c92b17992f0e7df818320b51bc638986f0897b12ec20484bc8213134c08441718aee05c41254bb796762d2a5a2c28500b64d8a2d7c373099335c45de86ec834315140d04187830e13222c5c59529822b2219cc5af07a1027604e858b0bba0ce257cc3db24ad2b366dc93ae9347268c9fe4abb9aaa4762559cd5514e51d261018749137d29964818a3f0da62c8203fc9ef2e2e1b4c03f401181be004405b4a6395662be4566866915d923ee2c888fa945b298c53241e983d22fa24d6c1e9145a077c4d64a939576272a4c2c3af0bc114d629a8984857f0afc2c64a1992e626043328a191281)))) (q (q (ReplayFast.packedGroup 6 0x17e460840e38076165409d40b38092104a050c613090a03d4699405980ea259a02bc0a10e71014e02b874b04121c6c0e7805300b2011c05982532912002c201843481670de41be811680b31c6c384860a80a71c6c384860b00a6015c20184090d060dfc02c837901c6110c21b879b118220fc0ac87110e120df4ac384a9016634c437684e70d4a298c47e837d06f20bd41a8807514a23192071c79b01c5056602980570b3e354402c871106f61c6c38481bd06fe0de427985c50d4a1a6c46882810c16102469886ed1151045eab080528167015c0e58717291a241204bc1830275016602c867f012d016602c8d9b0166370434e80ac8167014c688811719a2166401f80591b361d2c68287cf051230e43c3878d0f26204442480b31b3256246d7861301ea1214b298aa508b6358c390815f05aa1d6a059cd11022e334468282890f1a21243c787670f0e204407687930e96014c02c8d9b0f9e30e40278599007e308407986152da205646d784852ca607e462b8ccb27422a946b1872102c6057c0eb877d016657ba0acc74b00a601646cd87cf1872013c688811719a23414144878700ae167c2cc803f06f60dfc248935f190e004c2298d591b523694ad8839f0f9235ea08bcd1100b2366c6388d99190e015c04b867f0d3a370430a8d0b08f22bd204bc0592ade366a02cc059012e370402b82f10e2e1c24353958719a219fc3a58d1102b2166414487870f1a03b44248aa51b5e56246258d98812f33ec02cc37d2bb9015e02b8059012e0a0408b8d7f0e96267c38d87091a1a182c12e8d950f16339c4278d870bd2101436c8d90822f0dfc1bc88d103960dec38d87090e2e56c42e2860b088610444bc975500a5025e02c8057133e0dec1bf8d9d1af656c46d4828104de36ec64385c90b260dec1bc8d051a221d742c5834d1675016602c825500ae09dc6dd874b06f606f40e2837f06f20a145848b0b1c120d1c1a48a5903422c6202cc05704aa09f44cf874b06f60dfc682820f050a2c2402c809719260c84644405986f60dfc3a5828516120de45858593007a016408b8d1d069204ea107c99f1a22016464341178e960dec1bf8379050a05945858b0926ea0d1c3c3825d1a39015e107838906fe0dec1b1821704f656c44cf803d0e96015c08b89a309422cdc56587e10466213c6a293b31a55045e1be8379022e1d2c1048cb280af0dfc1bd8363042e09ecad8899f007a08c42e28057159611e432b84a0959723ac5df8d4489431d2c6628b0d19ce338c2468e6280af0dfc1bd8363042e09ecad8899f007a1b1402b84a11a8a34ac6628bde89431d2c12e93c916190d8e1b1841106f60de41b2837b06f230fa1b1c3790e361c24305837b080a34c41b14389841e33444cf8d112eb25754ae98dc108f2354c029958d1b69083e1078dbb133e083c688859b1a0a321c01e82050f16213c1bd837f06f201646bd95b11b521d74ab4937a80b3166c01e80590409083e388837b0e120dfc1bc820f07121464376971f06c90e7623c8ca887133414023837f06f2572413d8255071232e463e881f184d0e264cf820f1a0a31c41ce874b03ea0dec1bf837913460e240cd836306ce09ec36295b10942352c68a8d451a5618542e7937b193a02549de8853082a0ef43ab8d250f865b9c61644a191d611e4b2243898e220dec38d87090e2e0dfc1bc8acb0dda34fc0bc83650eba09ecad88e5a841f267c3a5837b0e360dfc1c4820f094234fc12e878726ea3a940b28a0d1b2112864cf820f007a34141be8379094223ac680837d06f234641798d19133e0dec1be837f06f217144878d4504f62f7cad88d2a8943267c1be837908f6014c34d9571094250846f74cfd899e13a2659c04716b52c36757975919f92b964168b4c942316b4508467583f6245c2fd867504ad2b567f280d324692b464cd81ea93af060c7c7484581a2036481546658c12181c573437586ea199442249c382be116a4e0cb5901a603647f349bb81a203aa4d4c9d715c9252620984110886582a437c9c1138626ec4d488f112911df63be886f2f092a56367848b08fe4ce2287c46d0a1e122499f44c1873e130215cc2b920a600cc77d465590ba195252ec59101d51bce35886f2800300043a4406f803a01ba0fcc3a303f1026e0e7809a8bb707f465945898b264eca232c01708c915ae2c485da871315ac1c449ad8b3e2a52459c3ad116507a60f489ac8f6b01943da48d783fa2c3234bc59d0d2d212e52e94308f130d6c3c4433f867e2592411c6e710951aa62d58ad480df0084037464583fa19122edc57d0bb513e62d588d688bb16745684389871211720f3c43f03ce54f441186a90a3a13e26b0c58d07f607626afc64d2e91355e024849f28e5340e681800908fe40d2681c47d09163e8a626c47d1dc10b5609882d495df0524278493b933624ec27845b3816a13ca26fc4e109be16cc1e743839b02035215cc035007e3b7a042c281070609ea004c0851dd2424c7d580d1006243bc82e8241189a57cc3c3878f0f1603b43ab87ad05560a0c6b995b7037e02942b685c920fa023413a8271063e037c15c8008946b17b427e8294840708c43cd4085a0ba1e6c04290bd146a437410196e707aa4322101d0ef049e538420a8085217a424c838825d0f16213c3c7880f0462166c51a90dd19ce4ec42f485e721a6) (ReplayFast.packedGroup 6 0x279c23c886501fa18dc0a98e2311fa00f46768e830202388c208854d0a9606241fa8425182e1a8429c4189946a39042a8854d0a962c1c601892f17fe11ac1eb83fb18ce16f43cd415390ca03f436a89e70aa215340d781ab0366152c2228a3317fe14f4541811503121ddc3b7815300ea011c4da444590ca03f42a6854b088a1dac29e8bd08ed71b540d781ab0366152c50f899914f61dac03a81150ed929464f380fd081215444ebcd4128d21e1c9bb83ef13ad279e23c886501fa16442a886d3090e11f424589e70fda38642018a4b993a39424f3c4870da616442a88e1f0806327472b47ed81fa219436985190b2215443f689e71496100c1f64a4b8aa2100c6a885751ab6327471949e79c1a28d420847ed8da616444f38cd91a421b4c01d8da119063114af987ed078b15442a7805104820f142b483c293cf100c2a88af507db327467240fd90ca03f471483ed08f21024753848b15ea33fa4d2c0950aa21534bfa89a487db03f471484031cc2167c04a80fd1c5221942a8854d07da1ff440b882b18523a1ca278cff134a102475340fd9d3621942cb80fd1c8a279c74384cf146a3984b278962946b133c2118b0693cf21942cb848112c630a47308817080a1f8c1088ea681fb00f4432859701fa3a1c2408b6d185103f61eb8c6d008e21942cb89e71d4e123c51a848d19fe2f34a78804501fa065c1ca4a358a9a152c4b18c0b09fe39824f3c8650a9a152c10884870fc620ac298817903062f3467f49d7880639724e8d6b718cd26962a6854b2ff1267e3f1818326d526164478887113e165c246896292f315342a58211090e42924b3c89d12cb025440993950f85258e40993ad2d8d251e3c8882e91fb121c2468cf690cb219475848f787de4da42c448659a9a23dc47e8e2f10ca0f5c7254865998223dc01a855110ca39941f79763100201dcbfd486591ee23f471785ab1d42219421186ef080a0f2c6bb8eab099e08dc475847b1d192466120820491fb330447b88650806399462f8dc291ef31cc66088650aa223f471788f7080a39941f78b9b100123de47e88650822325c725820311ed23f66608865080610244708e651d5608c466f48f78aa2153c66e8d7700b616941e287ef0f222b2466048d785e6347c47448d18bba146a1a4c5410a7a2b3427542d3975a2e7c1a48bca82630b4c39081308cd719ac68948c185ae182a2f5c5eb286514ee3978714804723042f483c3109a415c8ac853b22e6008c8b548c1a0724cdc874933d16464c6a45ad11924863f849208cdf244d22c612982948ccb2ebc332908b08fa00222c5c58b2ca6173c0048183263d21762ca885c90eb034443f48619dce275c767485d8b2244da41fcf830012313477246cf952a1b3c004847d21bd208e3dd94f48ccb2ebc23f848b247d197679492372112445491785990cb9014e0298664901b014cb4045e380a6178a3ffc0531a6d1f3e0298ba08f77014c3dd47c980a629e23d2c05317911df60298a9e8ebb014c647474b80a632f23a0c05313491cf60298a4a8673014c19c460580a61812084c053021105c602981708e57014c4c2414b80a6052a38dc05314e11c660298b5289b3014c26c471780a62a3a19fc053067d059e02981668bc3014c2f0446f80a611ba38ac0531a2d1c4602988228e13014c46b469780a61a5a378c05312c905de029817688bb014c22e464380a6190a0c9c0530325119e02984668d93014c395467780a619da35ac05319a51a6602986c88d07014c573465580a61bc2284c0530a1118ee02988f68c47014c48c416980a605a22f6c0531161071e02981c68bd7014c43a457780a621822aac05310b90576029815c8aa7014c3ff453980a61e9228dc0530bd913f602987408943014c39e445980a6188a226c0530e3110ee0298714886b014c31d43a980a615da1cac0530aa90e26029855286ff014c27e437d80a611321bdc053072903ee02980fa8497014c12541d380a6074a1bcc0530e5e1ad431d436380a6234c9e58553127d0d1e0238733270a05842e2879b068e37d42e28363156201dc2e28ab11ef21a945404363868e234c2df87330c16245c2fa93851bea171451e950706c62b6c4f380751e523de40d381550d361a941dc83bb15be1a6456e83791eb24d7cac380151dbe2b9445a43798b8a0eb421d8cb30c5628421b1c2a100ee3ca21a3c0471bea17144b1879b128e01e429a8f2882c30d1c0b043518f3614a21a3c43f17e10c86a41880c825f146ca94812f181a14ac605415f8912057a17ad7930a710b56029824f0f3a330c39e429794b22cf45db4293ad2233a213bc053146909be00a826e839b20cc3e381cc819b03341b3426f804a0a5a10fc21f0bd5097602987370bf64e0461180bf08b1085e2738acc841f17ec1cc8645287907e602983a90bf624f439585ed1cbe186a0e7c7c91acd0336029872f019907369db832682df014c51e88d30b7617142cf865502de12a4257950708f252442e282310c42192428696bb0e6e07840e6416f947a12a424e84af11a6103c0b786c1159d05be1da840f013e582c65f81eb018605ba058c0b113a1073602980470cca4e14b4481cb839a42220e2c0530b8a167c9af8d17002a06f62fd94ca8343123c50b416faa0a32fc14940c58bf2541406241638b7e33ba0afc4870011056612f816e822f)) (q (ReplayFast.packedGroup 6 0x4a407e806101de03dc44282b3012501860a68889025203f407288ab00c2164c44893b50f0e024c408813b041a221209dc54d0a9e5fba094c061075a104a072c14d00c200f42a6854b1112039444c8489133e218a072c0fd01ca221424c814d00c222242c9861f007a1674423869b2b161b1436f86e50dd610d420f84cd0b1a060409d8b2b1126177c44340e5829a018424197f7102e1f8ca0f888880c303f40308129292205342018407115622640c180e482a703f434d884681cb100c4448407113203f407285510a96054c39985c50d3a4e1c4708a8115d9054e07e85a10a9a152c0a985310a6611e423f86c52b1622120a9c0fd0b42209c415881110a206bc2f488850d8a38f2094c061029a04a46d58e6101fa52446728887081239740c1815318a2034405387570f1e57cc696415381fa52446728887081239740c195652be211e472885d51a5904a607e949102a622ac204812919fd054e07e855102a610240b28479093a269474197f7102a1fec1f78ea682cb03f420494912aca04a463689651b79054e07e88a702a655944b3415381fa11e425789a5113104a607e85510a9a152c1f781910ffa331c6a0882b0306269429984790d8a1d0469d40938356221a030c153029a01840498d5d1b4238a40b28c451a4235746d0823b01a238a4af985950f0e1e3cadb87e90eae04a46c14165913e325c70681970fde1e4469082331591024e0a9841080c305340a98061102e368471184110b5a03f42ce889f0dde024c2e38c6908861a3c31e8b06812703f444f8e290dde38341278c451a4200c40b28e1f0f0e1a6c0da87e90bda1b141e240619b4203f42ce87550f1a1fac3fe88131c26024c6c181290b5a2b8c30e8e2901fa227c0308165188a093c148818880c301846228165abe63482094c5df013e368407e859d1c46227c6ae81971c1a0c1c64b85ab0846004c00f8c4515c61004068861f17f221fc340812919b1024e3d18da1012635740b28e288127024c3aa8da119ba1f0c62241b581fa12b42498cd9035e38620d9c4d5049506be23f97f682a7054c71441898b3a182468384350b8d054e0a6818902a634820c4c405113d054e0c88e12829b03f40a98c79029a524464c414d995e03f40a98c79095a223c3a086c5035e31fc2a6854b008631dc0c487e3029a32d20d7ccbb0366223c07e854d0a9e183430f8621194e322c23d80f7196a117c2028815035e32820d9c15318f2136c07e4153997606cc64c804102a611e407e88630fba2044bfb8ca7092632ba0d9c15308f203f424e8ca72fee20543fd81b319425fac65d41b38806223a0a9c88f01fa054c65a8caf0e821b1465d81b31932100c63f8ca10b2a34d20d9c54d0a9612240208593237906be3fd97ea82a7223c0a984091931054e0a9888f01fa120c6538caf0c3e16743a0869b0dbe1b9437584e9086a107c268855482a7054c64c80410313223c2028ca1035e32ea0a9c409111d03f607e8153031206cc2048cb4836703f40d98c79197606240a988650916349c2018ca0836703f40d98ca7197606240a9886508121fe465a41b3825a062607e8c9910ca062407e8cb5090e5fc4432859701fa32ec65a8b05185d06beb0d97ea8313054c07e8865080a32ec64c8ca10b9e5fac9bb87dd109a4e8c63c80fd195e03f465d886526e25dcc64a4153911e03f643280fd1112054c44c8891031222ac2458183036a20c20c4c6d312f2227cac3884682a703f4432888902a62214423848f1122062444f81af115604040c8888711da133c42b94690f0e0f5c3f4889d032e011ca788061112d06462a881908313101c0c48886835f054c4428847091e16442a6854f075a4e8c24689850fba1f8c27f8b6b0fd203b44248c07112a133cb68956310ae0e5451c41898aa20fbc40087910eb2054c442803b106256540c488aa82a7054c44f81ab110e1fe42038898835715440c8889082a700f467640fd90ca03f42c88153035600f467683b112c61f8c4158c2f035e39442028e82835f054c0d5886501fa16444b1854d0a9e152c0d983ed080a339424d8e571816302429e84cf179a06ba1f6c03d0b220ec43f1882b185e1f9c3c894691a8106ce43280fd02a606ac01e859107621f9c3c888310fc620ac61781b3080a35020d9c03d0b220ec43f387911062258c69641ab82a603f443281ab0366100c20483ed021e0fea1f6c1ab036610242018e5d07da339424f87ed1cad0fee6968e5d19ca30bc4a3883087db06cc0d5815301fa21941f68e51185220544148c2f081239721f6c40303650e5637d819710ed06ce0d58e1302a603f44328d21080a388c617882f0f2222e20d5c86501fa16442a885cf2bc20fba0c4c1791aad054e07e88650aa2279c0a981891d26275c711418982a603f40c484090356101470941ab8aa234840c8c3ef2bbe20020c4c551080a23dc72b415390ca03f42c88a5102a606240c88551080a3274709419182a6062443280fd0b22154401e8ced091a06ac202819107d906ae2a884051495065e2a8854f135d06460a98189035611e427584cf09a606cc5e68045032e06444068395010506ce07e840510ca16442a88c9d035f31441eb8e32835715442a6854b16e230120c4ca5113ce11e443280fd1c4623f401e8ced1d0604044e8803d0aa20f5c7208db7146a239472e415394a2) (q (ReplayFast.packedGroup 6 0xb02175c44308250b762268ae2858f1a6cb5a8ba506e2167434d95d9057616ec03888d3058e19242aa8a3d086e27c2163d5d90d36129461982c180a6104a15dcc33174a167434d8be48567171432b423b8a76195a105c6090e2907662cb8bce80430084009859f0b5652349af87330d761d8c6b281d10876110c354412ba70e2ef2078c15d0dd602ec32586e70dc203c438381d90136357c09541d98c420ca474580250bb504ae13d81552e96316a078c0bb0c96026c37586e11abe057431086e7269a5b7cabe82c727aa32b41ab8017003e0ce49af804717325d2cbea40bb82ba188405d957d06a603c432c831727b903c605d815d0dd603c425c40bb8b3a02ec078c04701e102ee023812b038a1bac0ae86210cb258141a980bb08f20b740ec8231186107660ae86210cb202ec09581c505ba186a095c1d90c4207fc023891701e2057431097610dd61944239812b04161884164802504761042105c3570652055418f84732482346c22440bb82ba0d5cb1580ba83b305749ce867b038a07fc217415d808e0574328864b09e5057637386e10c4207fc0ae81d9122e1c1a0ecc1ff0c42245c105815d81e21bac20886210dce1b840ff86c5269a55f41638c8d06a6009487a81c502ba07641fb893a83b31044012801f0a1210042e4857b062e2e64a10813d269208b4b8889ef04620f0a081d13125524aac7fc8cdf251d03c631080f10b421b9c37081ff122e0714162867905ca07fc48b873d0e0e0b242e38b9904a503c6159801701e20acc15d86210b4207fc48b81c50216040c00f83290dce1b8432684a9086a064462981d907ee137a159c2b30c420b1c19485a103fe245c0e2840313710ace31082c706ae168437386e103fe245c38384350e2a05bc2e3423b8c4207fc87a969b0b4217f2119c427079508364698916829b0a0c1d586028137503c04d950101c61e6c0a683150529053604d80e30e22503c04d80e30d3e54040a681550e5e2a1c38a859d09522f920a6d40f0136038c34f879b2a02011c10688e90299083634d809a841713c433d81c480c301841ba41f780c2210a0e2c6e70dc2092a071c09b038a193432486510a8a038c023940f03d2540431788d30e5e182c1d285bb086e0d142aa865f2dfa07dc9f6970a83ef2d1c3428b48839f5bf45fa41c581c6026c39785c50e2906d68488489248d038e303854508261514bb285a72a020554382809b0d8a05e40da85c5038a13cc8e091192486038c7f041b58e1a1c4c1b141af81aa0efa04dc5450136234c1cd41ab860e0c6a0d3d677035e0a6a0a6c9df1e3d026e0a68bc7033659dc04d88d3281e0c4c18e872d032d026e5e3872f2a02503c49c940f008e54040a68359033628a4b3b85e10dda026c0c7819502f259dc514879b052a069c0e482eb2b0e06acae28411035f524c05f84c883571e6c8858b450e96082a0d3c79b052a03ec14d8a412b8a157490191ff090e47ca04dc19b032a2b3c04d94f501f60074a2b8295148210420b4c28f02d1065e49e8706829b503ca80814d02a7011c74f414daa02011ca078971029a2ca421f80ad12722ca4b348b1e829b540402389710a8a2a74362867f0f3627d40398ed51e663bbc797848b05fe557c418409788da143c0af90e6800718240a681530b9e025c0019145242a35cc7088f5e800705340a980970b9e16ac303860900064e1cb6d8e7f2e26130c267813d110203e48a084f7032e1e5c42685e70bd2268c3628682832f50ec697883a81f3173c2ca8d730bce3d6c426885509ee03e2001c5cf032e213442a93770f22443c2ca85ab034e484427b96172fca105400196db2e26220410241a7851a307c8c080fd1e45065eac0910e812f16ac303860911a6167cac38b4b291a08c49c394331cfe5c4cbaf8013003a130c26784d519ae4d7c12583af00be11e45108197012e06ac0d380950b9e06bc3a7875926ea4ddc42a83f1036a3154b5c8b8f050a46c20dac87b23b906be0d787c3237d06be01895770f86060c84541ab808e06ac81a8fc71fbe3f443698285131601d450741ab89ee1e5c42689011fce3f347ea82850e51025e04b8ebd1d7625ac5428ec8812f069c7c38ee11e3216443698039012d069e2e784f715d21e5c3a34197899e173c1d081971e02441c8b6911b21fa41647de80f503ed065e6ec88db1d9906462ce844d0b19054e3038609270e39fc26a824b099e50cc00e804d00265d7cb8985ab2db605341dc88d3086e10442cf958719ae4d7ca4683af0d621af423c823102a628840c8819707ba1fc43fa880310722e244628b7d13a62764b9589c4832f06443698009262e408c8eb8039074603d40c181ce82a7234c2d58e7f09aa092c35884cf28660074baf97132db62d740a94191832e3dc20a9c04702a606440cb86d3130601d45034197a03e48a48d3832f23a9064666790231bb2457a0b2cb3916c2260c5b18a070e464e2a0a9d3491d8a3dd477c8f6d1dba3dc4369858b2a9905362d583b90c0e182402388d3086e100c1838c9708461bbc00e80671cfe5d7c03784d50496119c4408055177a1704360827504f6277c55181a7153504ee2d5864f1cfd04a60a880f508fe358a08dc179023503f601a823704090396433978481275c4c652406180c2110c160406182a603f407288ab025212cc03088950c4235d2030c14d1112) (ReplayFast.packedGroup 6 0xb69c28737028617042e285bb008e04cc098827b12e2068c126831711a6320427984f106c20ed413f83f7057e00b20d1d6fd0ef104ce9c2872f0b8a32aa098d3850e5e1cdc38f85f92a0e28f4ac381430b8217142dd8231008e073ca708bb1018e5414a5d843104125de4b9c8ae3080e18b415781a3125602b40e582b102661de4098898c83470abc12a83e1284607540bc81a3068a0ca427981e90b0a0b0c23c80ef03c626ac1c287d10f8e0c8c4c741e39ff62f5485441d5866a07c40e941cf8b8216ec0e6d507147a056c1b085e282b732fc57185df016e18b20a1c5c50286011c9d28a3d0b8213cc27881cd039e2da4206870502b609ec0a18a3d0576093c2e085bb15c6177c55680b718f62cba0e7cc0f28ee5a9a0e6d3850c16002c2fa80b482b7093c12885c506e209440ad8e7500e217140568b1f163617cc4fa418d808a53c43e7812682b7011c1a2814300e217140c681cd02b65434b44415b808e056c46541cd84a2050c8fc85c50462243c39b84f3270a11e40058d4e831b011c4608737119627c40adc15b031a0fa421f8b46831b10fc5af415b887e2cd20a1c1430c0e18245a58437049e094403885c10b8a16ec1188047050209ec1a284f309e211e4a7784430e1210441b985190a820634b61834f03aa07340ad8bf4839b09ec12a8c1d039a15643af41cd815a0bf43a28a6d039a2e2a0c6c1e9284206320adc28104f6056c1a2843700e2011c27881e929de0636056818d17665c045ca418d8e4e5bfc5c6938d1429056e21b807105ae011cb6195ad069e397c9d284f103aa2884a77824b015a197cb838a1f172a2f64390938c8287094412785c509e253bc21b832a812f06442e48d728057025c01597130c12171416b824f0b8216ec11888d3080a0b1c2e4858d0322116417f409780565c4c30485c505ae01fc2e0824f0b7608c402388d3058e17242c681910ae2025c1ac89948057182421b85c505ae16ec469802b0822050c0c884670bbe09ec5da832a828700acb8986090b8a01fc2e097790b760b5c0a188d309e21bfc1d7825a8287104421b82d709e20cac384827a805701fc127804b2e2610dc2e282d70b7613c4015815b0e165d54034814317520caa0adc5c509e6150420283732e2613c401582d70c1210dc2e09779049e234c1258677149e082419582550b9208c4133815b015a284c3bf87c10ee21d120b2d14707ae3c0a0adc38f13de3764b88410d8c0e12b42e2820a80ff03342e284f3021a0334ac385c50b825de412785bb11a6129c256839b09e212b424a84a7008e056c208818d0826110c377883d00fe05920c6c4a7092a11e40878411008e234c2098443086e1bbc41e890f17f605944fd951b1cea5b0c52c8345037214ac0c68921066e144c691415b88f208c44698b8302b6546cb618a2d036e28aa0adc4790462073a086c0cd2b0e17142e097790462056c2798479021a2fd20b6cc3d120628fc59095d50da648443078f2282b70334ac385c50b825de42dd88d3101213cc2788495095a0e6c0ad84f111a60a0413d82c1284226dc9d7415b91a61cdca8d8e752d860d3c0dc8d8104d609ec47388590bc24ebc117826312421bbc208410d8b8a033413d84f30b8a0b5c06695870b8216ec25384ad0822104c4a48ae30c120ea42b584f0819b0c54127823108f20334086815b02da5a3c377835882db011c4b8415b8462011c0ad9713155625c2086c0cd0b8a170412797790b7608c402388d32922513c258839b021a040c1008c75044210dc221971302da0c0ca8d96fc82db25f44fd89772d564e741dd897a821b01241048047080628f4b478941130225fcb62872303c625cc10e8223273a06bc4b7897b07f2201c4bb40cd8b8a1704127977908f216ec1188047050209ec06694a3072a05b439b951b2d86397c1a78d81036e06e447385e110b204342ef82e706c65d4a086c479008e234c0ad810d096208841818549263240dc8b9933d18be4902181c7bd034905b62e0824f0b8a5de42dd80cd29460e5423c8231008e234c0b682232e1a5a3c1ac9491009212c420183c707360694110830300ea2872110cecb1ede3bfc7c58cdf1f11033613d828106ea08840669421072b4aac8fe8ff91e8e44c49428c5f07b20f5c9479299080649da110c3752a365b0c1a781b9037636041359521044233e2066c8d329465c4c03685f906ea568c581826304be266c0664375a73a255c9d7436388060d66b8e88eb12b90ce6523932a82b729cc0ad971d11d63d7455492d28637110cc00431595ea093c2e285bb0462234c19c82d706b21824221971302b65c742ca831b0e360c5462c82c70bde08142e4878f0f1606443f2884f0a5e4c14a0f890125d10d661278af523b20c6ca514339943650b4539431b95ea171412780470636286c8ec840d11825c4c39b872f07ea10ac20985190a8e1c5c0cd814905020cbea108bf714310c6e12785c10b7608c446986090c0e110cb89815b2e3a165462c82050f16213c2f385c911b2163218ac609270e5c4c202860715ea17142e0824f0462234c274871b058e0bfc2e487c90d690bfe0ad971d260a0b1c2e792d31a124c42163c5ef02b63764b8e42c1831e065416086230f760984577822e8583063c0ca86231a710aeeaec84a51866104415d95d9094a0b1c34d8c3304f616ec2ce8ae30c92))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec8478fa7219e317c82c407b8b7608c410e80970742173c03d88db0ace072c7de916d229e505c04a80f500a21cfa04bc8d3263e456c04b9228843b164403d901f22b64c4c91480d12d9621a4242878b041707543d682ac80f7173c9d988db10a6072cb768fbc80df07340078143008e01bc69e8f7a80df050c00781cd0dfa103ca838a3d010e561c2e085c50b7608c4023807b28660f2c598975f2e26004c00e806f19ae056c13d96890f5101ee9a486fd081e08c4023820b1a7a40a486c916525f616546b98ac900a256dc3bd87870f1e476c408874d0eae582c04f807b037e04545c2977d2645082e91983d9243d073625182e682fb173c6b98fb314ba454a08cc5c10b8a234c3ae872f2b15021e00795870b8a05f408c82c1010d046608c90ec82fb003c2e284f30952128c9a14119894613ca043c00f0b8a08c427984f108f2128c261933b0c2603d422d881b0f220a248bc400f839a003c24588d30a3218bc1cd817d010e046410d86d30416124403a8a3a84170734043817d0232086c1b7820a8437211456a420b846205f40078033039a122c043820b043904660e6800f091605f401988d30a32021c2e085bb0462182430380cf041608742e2977b001e03d40e68613010e05f446985bb0b8214643048607019e100c100848b0c5e0e6c22d881b0ed21ef4019817900ea0462067c4910f020afa007c17d010e1464ac385c10b76234c007849126be086c00b86090c0e0afa007c2e708f2234c28c81cd0c5e0e6c0be80872b0e0eb42e085c50b76086c20184430402033c84590911f2e421c30980030da616442e784f7001e42141de8c00819f16ec2e0851911a60804317839b2b0e0eb42e280d1019e3ea47d18f9f00061b4c48084f71f3a213460d8c0118321e5c20c88048437198c06c8a98839b1464ac385c504360734004421b85ce05f40438143095208bc10d8222845f100c4e0421b892212a423c817d010e561c0a18231045e0abc52b902283c700fc0f1417d82fa021c28c9587028608c410d8f3110c23b9c7c98ecf01ae00e47be84031ee656543ab878f05123c0a10dc14302fa086c043958704620b0c48082b110aa5fec76942c39e663c1406b8cdf1efe100c7ba42b1828605f410d81830916240406588528437561c1188eb51da2164448088550f225b2475b41cd8952335c1588013002a0b1c11d4087810e05f625482e6810f050cac380870436073416185190286561c043883f02fa3e1477380f517aa3b3a0bec2ff2a0e086c0a182c3010e1464469839b0b8a1b4c36c8f331ea623040be87371105073628c88610da63b440c1800882fb0bfc28c840f02fa011c10d960b039a147413d897e839b1714ac382c3010e011c46985190736148413389552eb60d1417f840f02fa086c2dd85c1039a1c841d689b305f90bfe10d80470b7617142e082c311a614641cd9587010e073439083ad086e100c22182010a42099c4aa975b068a0bf61f2804704ce25542e287f70fea1f6441c886b05fa26ac462857f13420bfc41e84f085ff0bc40f4945a85fb011c1f5951b05e20c2cb7489728437011c46985190736171404383ad139e2734393821b086e0f943fa88392e52253a10dc04711a614641cd85c5010e27341d6821b1182103c39b89b102fa2eec1c388c48437050c16180870a32011c469839b1e523cac5dd9387299e272427b817d1e4d073628c88d31526272c4ac851d138e1af4b56418582fa103a043c2c30a32561c2e28231008e234c0e682e708f212a41cd8087030a2304201821b0da6267210dc00904363f045549022843721fc3a787570f1e2b248b8915f01ea18420c2c2e70952561c11881850da600247f3821b223d061602388d30a320b9c254839b1339021e30482e7076a12a416185192b0e103c043817d87f200b2043c6090e0a1c04381804711a614641cd85c10b8a16ec0c282fd02fa099c4aa969d010d0bf600e801f12e209ec10f815a830b146430487370e021c0c0a185c10b76011ca19975f2e2600740ad825304f60bc4b44818512fe5bfc4ba42e78b8a13ca163c5c50c0e17e4b4b840f2d36482c27742c38b8a0b020e6c5c5039a0b0624884f2857f0cfc37885391772134428542b18b8212449af80170b8a16ec4698b81085e562c268872f038a1bca0e6d587028617140e682bf09520ac47f242bf8462340c157cfbf1f5241049a481e32065099e52689c90a3e27320e6d5870b8216ec1188031055e0afc16181cd01ea060c5ea41cd858608c4160800920b61664adb96cb20f61e1c3c7878b10221d5c3d680a5187606fc155808d04ce5ff414184030bbe13d40e68400858711f423f80088583146433290912496078c88e42bfab0e011c25482bf2122060c23f82b30136254a15fc5c505630b5c11d42afab0e45bc87181831412029a133d15d03c64342117c0d103062e74544923e84472d3c88f421da22e03447dc420b85121e2c42781e304160344480923c84170a243c6884920661b4c43e856d0785078e144878f0ece1e1c4089653300614949d041d585121e34424878f0ece1e1c408859901ea184cb29845b2742150c55241cf81ea184cbbd845a83973ef4068911a834727d450f828104f60fac1a7825513e504ce023828104f60fac1a7825512a2263c4ce877119d104c61d488dc805b541c01684910bc5) (ReplayFast.packedGroup 6 0x45a204bc3b103b211e441d8cfd22a500162e2814300060034007806f13460004002408d8b8a050c001800d001e01bc4d18001011a0f5c002cf0517e62404426885310221f941d893a3000a3b4c9ec84f11dfa130cad4408d8286000c007816480f73bbc88e911f006e240495081d880df00340a1800f00023c04553800d0006050c00780011e0200dc2e2911b05ae45e42dd806f088601341e5915b099e20ec5ef406f801a050c0008f0107b64592026c5c10b76234c30484430796313c0d9402d82be23aa007c04d001b003c001800d217617148a3823109e613c423c84c3005a124c97280f500de159422d881b0f22552a037c003001e1714279802d09264b9427884c308f2003485d914702863d8401a800125de08c410281290f0e49ec408806f19964952016c5c50006003c90b84f308f213c400690bb228e050c7b0803500024bbc11888d30736268c25f82052efa133c3c792cd0ece0f6496e8609011a046c4ec400d8006003c8a381431ec200d42e29217046201fc09e84f309e234bc23c84950986268c97992e5040a184c3c3878f10221d5c22d800d0f864032007c0010006050c2e28231001e01ec4d1809700fe04f427984f108f2125426180d9020e4bc47b191a301f200d446d804f01fa4b5c2b485d10f0e1e2c5ee91d30f26213c14194fb005a175cbb44107820e3d7c971919f11b6184c07e85d10f1e473c40c845709ea2522083c6d30e3903668a28ef5229245044808613109a214c408875708b600343e18fb0805b17a401692f127564ada04bc8d3000201ec2e2800f05ae000c2e085bb0826104430484f30d32163437f846680f7171400782d70002000c0a185bb0462234c20984110c1204340c893490bbe09ec11d8e7d013601ec5e08a58801f000c88781431e4600d42ca8001242a16ec11888d30826236c10286090c0e17243c58191001d024622c8882811b000c0a18f6102a249ec12691a125e6451c2e282d7021e00042e085bb11a61a642c686ff0496119c2ee92d5280e474203dc8d30d8a24fc2e483c280df00046cf815d074901063c6856d0e8500b636986d92571003e42789012431000600181430b8a08c41738479094e123c2528001001e00b44d18405269208143c3878f0f1620443ab87ad109e0104037807b242e403496a80d1187501ee2f393b30bd215b490692d125ae401436a80f510d20344685845b11e20ab2037d0bb276642ca026c2e708f208c4475402d801e0b9c2528479000608c402189a318d5003e00182e7094a123c25384790b8a003c3d8910f223a411c88f911710c61f74408977b0ea5003e00084050002182400182e7094a268c24784a708f2050c1189387269200ac00783b10fba1f9c3f0879310221d643d7884f005a3efc8ae95251e0500b69a48bdf13ba17a477c915722be41447da90f70ad217342e586cb0ea603440528091011e029ca7d82ad03b6148a007cef5228e44f44dd8fb08003000c17384a51346123c2538479005a000482691412292451c30980f5009a130c22d8815109e003c9d9913c801f003c001802d0286000477a913f01b208c417384a7209a123c8a080f508f212948a48613009a130c22d881b0f5e0aac1418815109e451c2dd9507147a268c2e093b1020e4402026c00f000600b40a180011dea44fc06c85bb00de171416b9507147a0b9c252848f0b82011c1e581171aaa528c5ab801d00f625c2000c02d05ce129c0018143000200d44ed4001805a171400182e7094a268c24784a708f208c410287870f162044427800125e6002497380f509e2130ca61845a800317140a1800305ce11e4253848f094a003c460802d0462268c1028787102201043c587ad0b7601bc1dc87370b82000485a90b701b20ab430980d9040a1e3c3ab8787102255b404684c30b0235540268748811b116c00693c11f35000611882050f161eb43c787670f0e20443c6808d25b24b9406c881f05560004968828302a249d4126919b050a472c57195b1156a2ab2046c61301ea270a020cedb1eb6073c7b1402d85ce11e411888eb012e003ca838a3d05ce129424784a708f2050c2e085bb005a0f6c7828ed31e0601049d18bdf0fce3be43ac808c805b0b9c2a085bb00de5ce42e2800f11821cdc16b84a5091e129c00181430b82011c469975f0186031c13f81f1005902361ed8f031d6e2ccc06b80a51dda02340ad40978b76003c0019507147a0b9c25289a3091e129c23c81430b8208c415c916717be4554599809722060a0c083c09f02b5025e1d887e72e5a1ebc155406f8b8a003c460873700060b9c25289a3091e129c23c81430b8216ec118806f008e19b44758087020e058404b92c91eaa42c4434803503a9041e15c8f59216a4b6410288690f1601d4105409782c20f6476d8f5b007e07544344087a5be4b3c1ec8f6280df230439b9507147a011cc02950507f201ecae4400f8006050c4c985bb00060b9c0a185c10b8a003c03784f080f7056c13d406f8a82011c24797390bf24e1439b827f094a129c46981f1005a10ac1b0402da6f2074c1fb804b0b1a256c0838aac801f000c1738479008e08c469e8d4e800717040018443001e128c530802c801f000c22181848007003cac383ad028617042e285bb0462234c04381cd00de182430384030006033c9a4807b1e023b345888f7080f7)) (q (ReplayFast.packedGroup 6 0x25c01184bb08b216342e4844b08062d2c22184370462088400280a901a225c413d895718ba231c05640a9a072236c7dd406f8b76102402388d30c121704011805f0002100c5a584370b8a08c403782f1062e08840d1819d00ea04ca037c10f00021714023806f13225d4c954406f800216ec02388d30b82017c2e2806f0b0e5084a8d93e9036e2ee44ec89c5060605ac3a286d31f1901beba98ff9255a429c47d92aa8047025c24e8609080610245a585bb0b8a043c16b88d303224d2473e85bb0b8a043c16b88d30322172404b800104621b14090806f0045025e2e2810f05ae17042dd800111a608c404b86090182048412580a9081208ec1cd40a9818208ec054410da2ea23ac97540a98d8a110c30480471ae202a432a841b003e2e641e7871d2e39030630488d30bda043406089a3087a11642c685c90836179c42a8791022a113c82b848d22ed04568048ac9228503065a5840908064d2455080c10441043602380a9169610242019349044203047dd917522e645dc06896268183030481c90e92636034467a40c191b6173c98e8ad9263102a630480c1080a043480492eb228602a496940c1934603648a1917522e645dc4528b36812f025c08785c511821cdc39785c10002011c0608e8517ee01c41db93a5049e103420994e107ce0fd41fb8547169a09c49e283410546118c1af848303cd03060238995012e043c2e288c10e6e1cbc16b85c10002011c08a840d26f20edc060411583d208c41fc83f507ee148408a8143076e093c20994e10a8e2d344b841158a4204a4038811482534cac8b1902702524ca20a1cecb1dfe3e2c7c481298b2a351c2a341158a420f6c08c8129267a40dc87385951ae61dec2e68115030205744a5841d129d04a62038547184a40240bc817e82332be48a140c18002171408782d7147a025c08c815f2692105446087370e5e17042dd8047046207240608cf3018e138420781610b92050c09481651f7645d4bb1915882cb236c81c8b6526350586469858d08d6151c5a695c882bf10cc0e484e28233025c08785c511821cbc2e085bb0002011c08b83f907ea0fdc290842d0232476420396a8823308c41e894a30026007c129935f08e2104cba28c2517de057c21e854704263244b3c9777169a09b204bc5c102c24d7c00a85c5021e00042dd81190796002c5fb934911821cdc39780470462326c19c8595040a1e2c3d6884f0556179c14185c902ca025c437416582f22d343bd9689204d025e2e2810f0e6e1cbc023970d012d05862dd8119079600048ec85bb0232043c209840d0b8a230439b872f0b8200040238231274a2e645d2824f11da0f2ca7f8a3d008e26f40af949d07c231bc06b8dd90b92158441a843d10dd057e86b92db2642120c4754119821e171446087370e5e28f416b85c10b76000411897c3023228f4be1804702be160c464950b0c5631740b084130a2a158c28c93a504f60cba0b0ca3d2f86011c005935f17ee004c00a8521128a0f3c4858a1909c6103c0e081b90392151c5a6851718264a620afc04711a616342e481432d1209ec2288ae300164d7c9a48bf70252004c1ec83cf25ea05f4523415b91a6056a0aeca43087e25320add7c303d60fe4be184e1039260020a1d32b22c6376481341299d963bfc6ec8f8a821f043c000908d248608c488c803f1fc237642e792270252491456c88be825300049218231021e44647f08ac90f16213c2f486c50f1e42341598479095e1864920411b8b2a0a2436994c0821f00048469243242644642cd800104625b24475878b08f22d0c42795a50565041e083810d91d645648ba947520ad041e8a180f998924baa078cbd311d64b4c9758aa91eb90386748854922e5036646988eb20124bac974803b1bb22b642e4819125d902ee985811709f2002c97a83d91edd025e02380ad0ce626a4149408dab9201fe140807b84f60d540cd8a0c80df02ec52a404d86ce037c1b640118022000406682530462490c88c8f2d0b6200d457a94910962491456c92408023013400080cd0b8216ec118804711a609440229597248646148fe921d00de15b42e485cf0ba2489c8e093a501c201ec00f8af7197e56c418f801123da0b3c3ad8795056901ee02280d5141647b41c8923880df490c624911880c703c49cc404d800203342e0823111a6490c88c8c490b92173c2e8899b244e470404f804d04a616c4a27804903d50136022868d15a2018c505400f838206e40e4831b038d00367dd8fc920723b2c8088595009e23ca002c2810a19000e2c188d8800300340a18003000a04f4000841305d600aa006c04d000b0b9c002824d001a000c00788b3000217142dd823111a611e424988eb08260bac20886090c0e014c3408191013609ec2e48a5913ba2f0c8bc404d8286000c0078005001a00042e085bb0f6201340078005001a000411888eb08f206d415986c50e39013688d8eef223a411c8858593091205441d88bdf16661f9c88990ff0ed22b8c08e8621096d003e0028003028601fc697813c800b02342e2814300060034007806f00f60b5c4d1800522fa3c0c8a88487006e0ec43ee88112e86003424385bb088601341e5915d0986133c8b7861309ee115a002c14300060034007806f00f602342e282d7134600040028037012e1f8442785891202457c8a9804d07b6) (q (ReplayFast.packedGroup 6 0x382037c2f100de0bca06bc0cd0b721ccc2cf800111a6026c17880d70c0e03c433887070d7a0364204969d1a3e0ea40b8827b127207b45aa40f181ae181c06685b90b3e00043cd82f104525e3435697bb00264d7c078958701c20a52078c79b2eb60384071d4f504ed038646f82f281af03342dc87330002035c9e7822881af033439982f10ce2035c06cd58729221a9a06bc0d7019a16e439980011bea182c11585f5003a2d3206bc0cd05e2167c000879b008e186c34d86710e6619fc000804711a60bc46fa860b270a078450889170c5634f432e40cd80021e6c17882fb019a0a541f588e8819b167c000945906e1032600080470b3e2d6a060c67105e502ee49e851a8153000463040a58b9e0e8410283c30c661e1a04bc6a50279024646885bc811b0f5c842406f85da5a74b9c834880d728840b88b9080bf2bdc510404d8452212c557402380021e6a008cc4304e5003646989170bf250cc0358dfe8017234c2dc85bf0e661c1c35e867106fa00042ee8171126211649ce86af29462d5a002c57716f100060068001000a03342dd85c5008e08c400580112dfa008c12885b105ae013423c804712e22fdc304806e809b17140008005001a002c0088047019a5bf401185b1062e022c0468c7b0057521405740238462094c1ce8be8802309ec00580050b8216ec2e2801105ae008c071872f011636049c383730a7e0b7426440238b8a001400882d704f60a04005800d000203342e085bb11a6008c03f819b04de53841318413082225242c6860900aa0242011c005002209ec140800b001a000406685c10b76171402388d3046230d4045826b009a0d9c2c6847929e22074078825312920c5c2028b751575002e00680050b8a234c57a84b1096a01241cd801105ae002c140827b0046087c12f812306cd008e005827b008e234c0028af5096212d41cd85c10092127c00685bb004607c461a826b2c7e0dec2c680c9155a4e1a011c00b050200141a2827b0b82000457a8011096212d4066823102f20d54ad88a69086e2d2c129822105e2001c01190371f7640e456c903a8047011c06880a70ea21eac15696ff1331002e002800115ea012424f85bb0b8a002c381860902b602ba005c0470b8a234c0028af5096212d41cd85c1000225c4008849f0b764e1c460800b080606941008c14801b000400280cd0b8216ec2e2804711a608c439b950d0046230421b802b05e20944185809715ea0ed425884b50806017c1108007033a1cdc0239537050209ec135812707160f3c07d80c9050600340688132812f00ac12887370b8a008c46082d72a1a00142dd80010462025ca9b808b04d611e41e780f12e3a101406c409780560c2c12882f10e6e171401188c105ae000400280cd0b76011c118806f08f2022c071819c80df0434078840501b2450cb8e8fbb007a2ccc63d8cbf220900ae0008005019a011c129951b29b1008e0088005821e025c01583b50b8a008c460872f05ae17042dd8001008e234c11880a5017600145fb8b9929122e1a002c0a501821654000810f046216ec2e085c505ae025c01188c10e5e1cdc0158a3d076a02ec0548407000a0d1420a804701ae4ca487396c90f1e1e2c40787ad088201bc15640d7814a03042ca85c10b76011c469810f046200042e282d7012e008c460872f005602ec51e83b501520fdc2c683f9080e541c17c854904ce5a743bd95211f4a10b401f8b4d15b205bc81d40c18b8216ec02388d3021e08c400085c505ae025c01188c10e5e00ac05280bb147a0ed405483f70b1a0fe4203950705f24cac81c90e9267a035c0c185490ef65a742cc9521268210b45a6816e817728f4023800b269202ec995968904f60304571870f067103062078339092e5f0c1e540bb80162fdc1da8a3d11a61654102878f0f161d5c42793b30bce17242c680c101c2103c05d849702b503862ca82050f161eb41558283109e4ec43c78757008e101c0708ad901f221fc3bd907704ce2074ad840f9a0763f4c24e8bfc81c34ca48ef83d90e1e4c02060cf6f1dc63b2c203887f1f1102a64699379022e119455b40a58002415c01191630056025c08785c10b76011c7488fbb00720294b44800b04f602a4571870f2d1902a67dd9175081e456425780eb0b2245da052c00120ae3eec01c8023021e3a448ba802b075a1714460872f2a0e025c16b85c10b76011c469841505f25d8c8ac840702320fdc1fc80e110fe1634b4e87592a4221542168901169a05bc8bb402b821e171401188c10e6e1c7c04b84790b8216ec00080470462017420684130a3204340158e9122c63eec8a19057283e00f43f387df16661d643d7880b220a33c4156960b082a1104037d70d27c500ae23c88d3113623ac2ca92db2012387485c811501ae3764adb87870f1e1dec2b685c9239a03b43ab880f02f61634b0581bf014a155c20a808f24a611045128d6302720ada011c09708f2171408782d70b8216ec00088d30462182422180230ae200ac2c685c900de04f4b6d80c1082202a45719105229a43ec3e68fba818311e41188405020d02a647580f880df043c0008097004611e4118825100de1014078406f84a217042dd88d30b8a043c16b86090002025c01185710b1a172423c82312692043406c89dd2285008e03785c10b76011c46985c5021e0b5c30484090002) (ReplayFast.packedGroup 6 0x24c4147846f0c1a036c0458af50e2e252206dc001086e011c06d84090d9e1f6cbec890881b71e6c21e82d30b862754bea8367268e05e4a0240d38b7e1ccc2fd88d3015e19c40cb87071a26187432d40af8b7e16e400085fb008e0a6422e8763105a098c30d4073a90a296a02dc5b90b7e234c28d86930d4a1a6c33f860900021e6c03784112b0e033c02d827b2d3a1774272893109d64d2430684792ada01ca04dc9e913c227ac33489e4811f181c39981ed07d650941cc810c8113138426e8147286501ce897802d01ea44cc7d78a8d0ec244aa02dc0731e9a4acc01684092562217489b80af00b501ce016803308124ac47ff818308064a54aca875910aa4acc42e93b280b7100c94a8cd51ffd00b6016808f2146016c204909c80b742ac7cc805b007a164c1d6802d011e428c02380010c0e182483f84052142025407593b317be0344426885308f23b5c9bb87570f3a5f94aca84f502f214e42638b7e80b7011c0008e7520fe0a0474f402da15600b476b907f20963e6404790a318be01cc20190a0805b011c044809b213e41fc7cc90a92156412c2ca808f214608c412796cb19be41843c390a100b616943c984030432580484e828320e623ac0168cbf121a11e43a090a6813742ac83f904b1f3242a404790a3017a325c1188cdf2141023e7cc808f1dae026c84e800111c1023e825808f0b2a42aa047d07f0482034c018891907b21b743c7878b0eae203c3d6884f21564f04ad585e70bd20ab404785cb03b60d34bc788710842110204dc09b07b63b5a04dd07f075a026c1ea8231017a427a06bc5ab012502be11888e0813742741ea90a7213e16ac60f809320962dfc4754073a13a090447590a707b60f5c851909f0b5601cc049c00118d101ce2d5847916fe133c11980d6807f165407e402b953a00ac4fa815301f202b40238971008e5e7401f81530e6e10dc0f0403f82a61cdc07c8155007e0d4c49a86251cea308c1d485b505ca350c33e403f965a054c07c80af0e4201cc1828737269e296407c815513e22ca45f6867b0d161a2463180e127ae20dc4198635036204d409b8209164e1e6441080db2992114c123402b82a603e40aa802b14b2026c02387372a3601bc5cb8319068a0b343058437015a25c458e979d165a27d403981df0e421aac0578b290abe350c3448c630ab62f5c41b883301c218c40d687990f8e08241238325007e5012015c04702a603e40158a05128227e4501979f0e4e024c4fe8687106e20cc3f988211406250450289df07c60cec58783b913ee27fca428ca529d6112c500851f09f5024e37b83b907c500ae015950d02a500ae469804712e201cc08a815301f21cdc3cd83192f9600ac2788d4309e60a840aa80930a7e15bc08c97d1067a2c5428f8b12823313cc29f97cb02aa16b43c2819106e61b1c0d3979c8057199cb89802a8127054c07c879b02f205541b580930696571a049d4832f960c640bc84f309e2350c12586c30a6e5df4a758ec1012616ac1e9411582a61e6c07c8529052a5c4c27881530f3614a407c815504b618fc35697cb0021043e0c881890b5a1adcbe84107888e458a07dc0fb04621e6c6238106821b011c46982f10d920672083c23106a103ee1188735020e04341c580fb0bf61d2c087837e81f703ec04d8226821f070c0e0870d10460a6a086c231020e1e6c39a93e9052a06dc0dd9431021e04341949494821f08c439a94252dea07e41b5410da862043438683310d5904362ff851a820f23bc39a839703de03e435282310f3625c44fa80731e5903ee114863b0666338207cc0d90e6a4e1a071c03d006e010c75b40d98e6a03641c9942501c603e41a785bf008e234c2dc82310f3614a4a188671009a181c69e8a8081f3234c118879b02aa09dc49e813f06d503c611f87a11e95038e39a80d927d206ec1c985bf0b7208c43cd820f0bf65d7ca4a97bb01c616e42df820f04621cd49f481bb27025e3400f85fb292a117445b8437008e07e40dc942511a61e6c33f8263026209ac36d893126921a9c30684fd09d611e409981a300e603c47a68b251a163bca078c23f1e063b4c78287b71de103662df88d30b7208c4186869501b2095ca18978d05be21e41bf86ad0df25eec00f86bd0bba00443c4828081c309749c140d98d4a08c43cd8248810f021c1ed891081af3564267801f0de21a8427440c1a65e1b54998406f80020bc4a8d88e905e2035c06c80c100021e6c178806f027a16b404d80e101f203c4112827b04c2012c0b440f18ce200040788a1081f30bc4000879b00de04f42fd85f90bea2e4c303801d0ac103662df80010f360bc4037813d11a6026c0dc80d901c2347c07885fb1726245c00e82bd299903c633885bf0e6616b446987070d7a05c413d40e185e2546c00082f281b30bc406bd51b000224e2060c0c105e2546c00088e8819b04ac20840c181820bc4399942500021e6c037813d0b5a234c1798e2d14be19c411581af0bf6005c0b38697275e5f5a060c2f10e665094000879b00de04f417989390ce2000409181250b7e1ccc2d688d3051608ac508801d0e561c342fa8ae480df000417880cd0e66509403780c101b101be17880cd01ae167c000879b00de0a540708733081215042818df526be00545a6406f85e20334399942501ae16e4000869300dd0386178969d02ea)))) (q (q (ReplayFast.packedGroup 6 0xcc05f8765023a03cc8f4862b03fe03bc08b80e100f2020c2488992822f16ac267858d08ee39fc1ff8116823f020c7948033017e1d9488a811d01e647a403c8127099e11cc248848f241e04a491993f3030e047a093c0830b3e264a070cabf27aa061c16c8a80817f01e405f92370926187c07085a10d36335c32980170126048e1bc8dd4817f44543c6808300f20a240c38a810d4a1e14146899280f3048c03c9237095a12a484480d7024d01e609180831e5202fc88a815723f201e42559089051208c40c380f58d4a1e1203cd22f0c2618bc09180f500f2422207ac4a72466020c7949115241e00d46d69234817f48bc309812308f21e1c3c68811025612ac2519089246603d422d84c3017e48d2095c78f0fca048c23c80831e52483c01b85970761048e91795d9246e44542cc8123211204ac097c7870f1a204442480a08257048c84491152bb248dc0418f2902ae0a248fc8231030e1a943c280788247576491792372b0e483c240920f2baa4452070c08301ae264a041c083024630cc470955d046211e4251849101c248ca091c08302464222041c047008a020c71684790956483c3cd82311a9104a66a78c1f1501049e091899280f348bc91b920f024601e490784831a9d01e607a8f2900f22a2a092c5ab0171048e15d8203222a483c61b923680e700040154071800201c43cd8f4680e344c47fc80710e764aac2ca8123146e08c456480730f164a6442789972bd20f648e2928f250a07f42ef85ab0b1a02e4387842908ba4ab448084072551048e95591fd24ee44c47fc807118be0f6c1eb928f146e4a649428a91060d04563878ae2819f00040904069819e01a416f85ad000253441168011029213aa067c069019e045400085ad045a050466e94d129ce0a2a090c01129a104660498010822b3374000802b008e0b7c0818f1e81a716b405c40cf8b5a01a400094d105be0044b9c81c9292a17ec067822d0292185c08a80d304c604640908df5018a104c05a84ec824316b40fd86090886058c2784119978a13aa069c5ad00d2534416f80112e72034a08ac26101a700ac49140cfa9a2561c00840b1829a0a6a04ec18f032a074a043c57b0ae602e202fc08725f9016ea09843480af561c204859f11a600043038609022a017c352893d027e015c0158ca30161015e02f85b90b3e181c304811504f6234cac386a50e161af449e817104aa0a0420480cf088626b434d813f0cfe00045a58403086e016c1b388a903721394275847901a64d243cf805705ee090c57f405f8002167ca2c948d0172181c30481150806102408c809d09e60a0413d83310e160ed4248805f28261f5c0238535053a2bdc0e481a880bf50740b9805e813b0464140859f0c0e182408a827b066202e42d1800128b21c2c5a595870806102409093e7013a005466b935f08f21244575851128261b143eb831d05a214a438e41218b3e181c304811500025164a46870b01920a7208cc00129065f2c2cf94590c0e182408a9587081200ac0588119134e0cc417a4119ab0e1024000802b16964d242cf80b90b465164201811919ae4d7c23c849115d60b442308a270f4104661da84f2822b146c089c43501710436140802b0161040ebec97da80af3bbc79988d51e3900e601c811300ad03f6ad7828881c348bc91b911503c64222064c1c91209031e00f9438817f2124afc8638817300042e340af8d4a002a008c0010f36004439b8609001623a47a39299015e0f6c93b40af8022182400580010e6e23a494c879b291a5292047c59d292214b2039c4090806040a008c0110002002c0238073004604f42d680af0386072406387b51a521c2c1a18001011e14b2057c001002201cc0118295001617ec56280af2d8623a439d852c815f000429681b9011f0a5405c873b00de235c72f84ca80e70044000800b0bf6011c46988e1291a167c3c297cb0b8e0a74a70852914ce16a40dd81c92d86138c43980ad1582278c55e97b512bd004600085fb0752004403982951682005c00f978d019205641624073800217ec0238cc8802300043cd8001001617ec46997cb00220a7409e81c90b3e141a008c001052a002c2fd94590f0a0b8c172859d0496004412f88ad04f100462f084a126fe10f43e580b9157d002e2fd804711a61ccc00085b90b7e002c00881d1015e19c438386f90bba52549c18d2905aa09ec14a40119bea10dc2dc80010bf6234c364869506fe1be4008830d0f36023c14c82550bba01cc135978d017d034e06c8afe817f092457f40118b7216fc46985fb06fe1af434a86f90d3a1b24005847900021ccc33f801100561df471d8fd92412443405f803b11aa09548f293830752592205fcfd9241244348dd803b11aa05c48f2401191a617ec34a86f90d924dcc2fd837f0016234c00894fd160601cc2ee9495038606ec05f891c80e7234c2fd869d001637d4399893108b212f2008c0010625002e2fd804711a6034c1bf85b90002002c14c85dd0d2a1be400886c90b7e1af412a8df5086e1e6c03988df0a8e04bc57f80f92fb23cba06dc177045901ce06980010626002e2fd804711a6034c34a86f90d920004186879b001600ac3be8e3b00d7277c790400b81a60c3416685b90b7e234c2fd837f0d7a1a5437c869d0d922eac1788df500021ccc13d8261001617740b8806b00e6) (q (ReplayFast.packedGroup 6 0x16ac08a4123a66640b48b48b11261d0226044814a82430fac54e40c7899e031c6ac411f84f203ba08ec583057a09d208cc28101df03bc08c406b80561e6c03540a993be02a2087c8d30d2a1be2077c00100562e9402389df0d4a03bc087811d2b0e30aa08ecf211daa5bbc75e410f80020464352810e82332e94000802b008e277c7964117963e02b44b883a71651043e5cb831c821b1b84089410b97320632084c09d04d50416014810184f600aa078c69b0126288c2d485a70389014e5229163257e3de4994932d174e4c8401a8afa806f03bc3528001006e1c440294037800200ac02b8047174a00dc4ef8f22806f2e94000802b01de015c0788037008e04044ef8f32820300ac08081d90fc2213c48089df1e61040601589df1e5d03c601597731252010e7778f231e665d6476a4037806e010c77740ef974a015c00080ef01e2268c01589291dde3cc47918f331e42575c36a878b109e17942c485d11e4e32fc78a40f18d4a0004a418607083e021c69787a5021903be35280010c12181c20f808701de043c3ff40ef8002015c5d284432ebe00ac01889291dde3c8c79980ef2baa10142438a3e81df3bbc79889151e4d039e23e81e281c7085ca4240df83ea1302067c4a92bb1031601a89188167072405940b591a63582059c1b90211023e1358045070501262cc859526650116000808f008a021c1408049002a004c7568319119e0e3448d808b279e06ac5e24049811e00bc02485b080f70e240424045818a002c0478013050209ec00a93e700fe246c1bf869500f6005c06c80c5016a00bc02280490032022c059849b0c5a16f4189939d156502ce30380b280f70a04024807a818b1a9404740b5811e1a74041808f0fae000418e408f8002011404785290b5a004c13d829129a2005c08c80b50262237438094830a3619aa05ac045011e14a42d6801329a20464bc68281005e01249d78d551246033c0629773092a02d2067c045011e14a4009978d275e004c0178045009213ac55940b5914605b2047c27b008a0124009808f052204f2047c0450092004c04780b4818b004c0248045005e5e349d78ab2816b048409e408f805e01140248019002e004c04786c50176520c09e88dd2f1a4ebc6aa89030e3a30f2047c27b050201140248013018a023c09e94d104be2b1c05a84ca818b00bc022804900261a6c56380b5018a3554a1a8a64816b00bc0228049003200540098beb03362afc5328d59114501fe2ec85dd06fd00be0398281016a0124000802f00fe02bc467402f81be0004039802f016a238c18e8073050209ec00a93e7019e038c39986070e0d037e039827b0502038c00c80150e5e0d5c06f81bd032d037e000802f063a02d206cc8dd0b0602da017c0b501c60c341858381019e01cc0228049005e005c00a83eb01160a0413d87d700a6181cbe589a312360a0c06f8c7b14de199c06c40df97560e2c39b82e1051e092c28b85050f110366154971c819f011405a80e300e6012400a8013050209ec20984512ee6066c067838d279e246a067c27b0502033c06f825f01b22aec1268b7481b3336c55d40cf88a2104c1b3827503321b8c3748604816b00040718073008a012400b8013016a04f417294d10bf6059ca4188dc818b139c04540b581ce033c07193af0092011409e94a300020054be580c5016a0362067c0cf01cf01cc13d8281000201140248019002604f42dc822b04c6002c47f89312ee6146c35c8948819f038c58b80730502038c02280490026033c073808b09de0d5412d40cf819e04f2073ca6f01c7000402280490026038c03980e705020d3c13d801501de4f9ca65837f063103be057831881cf0c4c0098049008a038ebc6813c81c31cd446189270e0e0cb42f0409f813e010c01d900681b3022c52f8560813f24cc89f403181c6316477a80311f6100f604f803d1d7d02fe36a93c92901027e000802b1e3d00f613d82811e7a3bcc2cd8f1f027a16b44698f4b007a177c04f83810e6e175c9c393cf050617ec008975f2c16101426b819101b23d247a694eb0da6121c54b8c8d1e6900f67a58f3d007a3d042e780f11bb1027e78f85ad0002011c29a85df013e234c2fd825f06ce58d43978443080a0644264409589e201c2041ca2300d901e6140802a80db167405c406786124f52014c029246101660368640807301240238a7c8067123c6ad857d2e7235640338718805300040418f2900f2016423c80bf243601441cf8029006648dc0709587211221b47ee8be3080e445491a8831244a07cc1e087870f1e025401c958e81c301e402c8479017e020c4c940338d36024c0918320805301e407084d300b211e405f801701de00a400f81010216537c8448033010e35ac90796f7091a48dc21787a481c301e402c847908e60384077801f020a0404277803381063ca4844803323d21a6c3528d1f246e47e4bc6911515020fcc8c140e180b211e403c847301063ca4a1c85830aea189ca41851b0d4a20b42fc8675124a47e48c1823d114102fe2d584cf1ab20f2c00f94390c4e520c2fc851a80b301648449587017e01e40418129132502fe04180592112561c03c86a51326520c6ad405980f2020c79480bf02a247e43528059099e13c202cc0831e5202fc0a891f90d4a01e44c984910f0a039c0c38058817f047c03c80831e52) (ReplayFast.packedGroup 6 0x8c000813d0072534400e801f02ce041408e820c8073000409e852d006b2494a184019800200a4015859d11a60414140802300321884031864312610066014808304d2000403e8011147a024c50880351f22278a009c013007240b2009c0231d8e004c7db8051003232140098fb70b36030a00cc013091a121c81380191f4101468158013075a027c7db80bf200100e603e902680335dcc8144013a04e01f47db902d00ea401c2cc8013204a561c7d0828901aa04ba009d007205a16640f980752b0e3e845f1902b002602e42d18039091640a420380a52031004e8039587092240b403a8fa105121e1c3c688490026557476387c50cfe1a947fa815100cd004e248955d1d8e35ac0098d59201e01441cf80ed002a0064ac38be31f4216640f98fe901e61854b6c96d120561ce443e831f059a40a420390190b9e026406f8fcf1f8a0344bc688e70d421164048403980723e84816807505121e1c2cc878d109203b481580a11fd203ccb4586152db25b4468795631ac6075c43e818b0d9603943bb40a180ea00e47d082890f0e204480380d50b321e3442480a1204a40ac39890011ad6004c6ac8017002a167c9bb8a1701ae4064203902901fa15b408d40d789ea18ac1f385d3081e3f3c28083290596176c28d8cb081ab01d480384a30922039c814405d8a7a0f7ca5488d32a12103c02e83fd0766163406a870108d25ab424f969d033e00044708bda81ab0f7c106860a81a75b0c1b340c592c23d72060c0370491006600c857926bd014eac38070807302dc02780752b0e03040298039257e1b5c99440c180a600e4a4880c1258100e601c805389622bd201cd49100a6031437a803904a62b1a029d491018a2bd4258849f174a014a060c6cd01810316062807900510316126949101a21aec3b18001018902de02780b72922561c57a8479093e034c99693210c26409c685916281a719fc068c59f01a50316008873314fd02e62cf80b88187031401440b7809e01d401a407b81a200a2010c021024900d6ac3803511c2011c0934035808e042c129812d2b0e0bc4041807b042a458c996932b264200d43d98ba718824ca2042c8e306d901ee096807b0d46167c014802b0106561c005860b11a62bd449684b101fe099406c407ba906167c106845480eb013c014823111c22a040c380f5020d013e02792da80b3002c05c404f809e01cc05b823504c2030c00080d7099e4b6403a88cd29c20f24166913f25be00a405b8001017a3d64039803504821664102878701da021402c927301aa42d403d886881ab011406a4085a5be184c92880f7056d01d605b975f009f013c17880b70052000405e85b70279013e0009273009e44fc014808327f202dc05e8f59018a1e2c3d685b7145e4b7c96e83b9008e01d41ee808512da0ab43fb86d50e4a1802027d13f0052020c9fc80b7017a3d64062878f0e9a16dc8cc804f145e0ee44df92db07ba1a943fa80ad10722ddc4f640f18bae103205bc0b7174a3d640008102816f00043cd91d9027a000407894d1003a28f45088073021a15cc05b410d827a000407894d1003a28f45089431005249cc7ac82452a0e0434106851b0a59043696e80f1023a47242e888db227d040e023810281e344fc0398029200e03c41408345021a08c4120879b1eb1043696e8283258e2b243c3878b0f261eb4af79199049a0bc402380290f363d6406889692dfe0a9a078c001005244fc939823f200e011c3cd8f5901d303444af407380e600a2010c0210472344a067d77f2baa3c12054c8ef061a0c4414080fb1539028e0c9836681270004041807d027a0044508408382321a742ce8001063a0e34086808280fb0004067807d11a61a6c04980872906169c3d28a2306f2252203ec07d05761a6c2ce852d06421c4408f407d85761a6c2ce84a90a5a03c408c407b9eb2054485a4005800a033c0384005800a3d0c03d8f3c800b028c054807d000216742d580b90c0e001409e40a98146167434d80010a59028e02b807080f70f5403880d71e7d009635386712861006e0129635010a00042d680250036028c48f94db0b6e01eca2c859f23b2520ca1894d1028a007c3b993e105923ab45f0407b8002021401285ad0036028c48f94d1003a50c4338807a8037234c00d806d0bea02a2051c00100560214012872f014651642cf80e90c15028e000802b010a16b401288d30b7e24f4051802304ee17ec5c980e9002614fc9af40e98002330c074406f80de01a204ac8e9012902a6469893d1a0d0216012804711a61cbc0009385279e182c2fa85f700365bc46b88085081a5a6c00e80812866243449b8a9c810b1cbc51e93cf270a011c6b5801500f60784b4480288037006c0364025808e00040428057004a2d6c0958001026200da012c085000216b404980570256181c39784431ae213cc29f85af1292005400e8025167e5342042c12b010e00040548011022616b4a6d94d1052a00740424113822602a40008cb28153000405441138002044c054c12b015204c63eb831c81530004023802b0151044e095872f0b3e044c38580010f0a2d2c0438607052a397c0088085004a04c4174887300e104ae30388d30e5e000449e81970176002c364879b1a0e1bb4a188409027904a601b8a7281cf039c81240fb81f60c4a092c59f0249049eb47895e822b))) (q (ReplayFast.packedGroup 6 0x14c0118001000629ca012c0230e6600040128294802f008c399800100aa005c14a8027004b00440528024802f1ccc22c80730b7e16e428d84910bba35ac00b802c804f0154011873300020a540528d6500aa012c399800100460a5405286a70ce200442df944f08b201cc0018503004e10dc294809a80ab1ccc22c810f011e002403440538b7e16e40258733286639fc00e801f0cde019c125808100aa01d40298459099e11d4569847926fe018c24e86a700d3046413d836480c71ccc0118001000619fc049841109b20b6a029d7131cfe008c2dc864f00c6025a025c733270d0116092806a805f012c022802f0251013e9c28090808333349ce403d80f2001a002c103000900ce03e8010805b013c23a40198046001677980331e7a001475f805300323d345188f491e9600b4245804080333bcc75f80331e7a3d2c5d1801880673d2c1d6813d1d7e3bcc0198f1f007e00ac140827b051e3bcc79e800500d23d34bac802d013a00f2019cf3d0b2608c456488eb0f1e1e2c3f2884f000a3d345f393a3042200b47a4807100663cfc1ea8f43080a4ecc7a0404d8b5a1cdc3388707124e16fc32286290162013203cc5f9012100e6041803880c7018409d400d8b3e0032002c083000901864d68124809b16b4026404f80ea02d2020c59528d20104a6240499daa0234841403f80f20184027803f00560124675835d158d018601f802b19d60d6c524404f807e00ac675834f1571012601f8003015a22ec45e89e30be22b0a01fc345000600ac675835b06ba0d3c056804905420174028803b00c2018c0278b7b19d21c84295868b106e20cc483877501561f1c01f86310c6a044419395410cc20adc12c87b8809300ac675834f06ba0d6c5358b6711ea23e45b981dd16dd00fe35583770f8e07dc1438326801f0384084978c800700ac00180af007e002c39985b90b7e04ac3498607020209540438049086e028c1f58afe800700fc30380230b7e16e4399807b005609ec015803f0092029c303810f0b7e16e434a8733001256c422c80b709c2003c00140b7805600fc30380a50092029c087828100fe02dc1a282f1086e102a05bc8af0716052a053c607014a1ccc3b18d650e0e29d2052c5b908ba09ea03dc6a50d26015c043804d0279012607c804900f6028e399803f0256002c2df85b90c0e146c03a802b04f6008c02b813d051e098414088e300de064c066407b809200fc01186070e6601ec38394310a5101ee01186070b7e16e4399870b00f601342944049805609ec01f8607005602bc1bf82810b721a9401193e7003a0c3c333403f8e66001c9e79385014603e41a3829f054a00fc21c804881471ccc9c28af1000d028600584eb0e6616fc2dc85fb0016146c03a80af159a1ab4ba7826309fa01ca035c4073009011e023806a813f011c08b400391a6000a04cc8d301750136469804c8123011c69e408f91a61b2202ac8d300a9021e46983ae8103234c37c407b91a604fa03ac8d30d7901ce469893080cf234c1be4063808e2232030c0471115017e02381f080bb011c4c74051808e2672027c047128501260238988807f011c4c3403b808e254201cc07d116100a6209873709e2052433d84430c0e021ca41801b049600a401b8a77275e22b4a758416805313c40a4867b09e60d3c01486c305de5c4ca754029811e0c049bf9433097e007c2624019880e3d02009c6b30d7e0da2004c8d300fe24c2003c007050201ca003c03b0026008c00c803922ce459477d9169000e240442987570fca07640048875005100e600c8023002600e402480752d961e3c3ab803f0012060c0538b590916032a01fc03900ea008c01d8001008e1bf44af40098002013c47080b7057201d401d90d920a6436c56c80088077014401f8013003200e401d8049009e01d405b820521b61e2c42793b3080e432a028c03f0002011c82980b7075a0174028802901e214d2028c001020900fe0118013003200fc7be9167266600e4418804f0f1e101c3ab930d043630ea01fd3470032004c0008047007e013c03a8407024601446ec85cf1ed603a401440518b224d1c0098efb22aa01ec075403f803201740008047075a00e42069169091a2ccc88185d70a6a00a201cc0510032000401f83ad004601740048f7f00be00e4a4185b7265a46b411b88eb08f2120c0639326807f0eb4011805d0026014400080191efe4ccc02f80390b6e4cb409e91ad05e208dc01f8dd9015a1e1c3c584130ad217342e58793109e5dcca7d85e925821b44030405180020eb401c9483003618bc1d68023008e575402884792f5a5afc489405d9bea22dc02e806300e6247c140827b002228f4033813d08260a3c471806f0325019e000948d01a203249c0406380ba011c000808111c2021c0088029017a54142d9405d8046017403a83ad082600042fd88b7279e1cbc0148119020a2eac0c3802b04be0a3c051405d800202b417885fb116e011c014802b02320414b1a834504aa097c0318ae112d22c0456b81e510e21f4c3e888670f8e1a4419387a715e6294c02e8afc80c70d14000802b05e25bfc467878280a3027c0278f7d1df63dfc3d095d52eb2173c24084871dbe3dac7bb8c9f1ef500e66fa8023000200e4a188051027900e601c80518d4a16fc399802300024e14082840d022a476201cc6710b7e) (q (ReplayFast.packedGroup 5 0x19408481030085001e000800b004604f4003805708061024008803f0059001e0058023000204f40038003017217dc42c88e8800f000c09e812500020064294807100fa015cac3800726922bc41ec8045251244a49458ad9250d002e000879b00160004015800329060c64004831d0e6e0e2c9c38091000e00dc0068a730bd631ecbb083cc801b00dc000802b0806102406088b48017000c00083190012002c1c0873700360d3c0119387001a001c303800f007e5d7c9c08bab0386004c05c80570806102402d953f0082210428840138006000401f93810506020c4d1802f104a053c124971d09ae17ba007c00d000e000c00083190016006c1f5802300120d3c13d825515fe003c03b8f311dde149c3d082490b9e015c01484051e4d003e0288ce900761dc402e400d80161cdc9c38090801700040018319063a53bc04a4009800600041408119005639d449c809e80071ccc9c38015002602a4005834f0e66000c9c385bf0b721a9402c838b0d2a0c34303827b001201fc22c808880171ccc0098003270e1a54054830d0036000407d812115e20dac00386070101000e000802300060a54005813d00ae001c399804e8017004c01180030016000414a8693006a534400f81670c0e00f2005c001052a1a4c054801b0e6617ec04097668007004c054800d0002000c399867f2d860d3c0dc81bb002e00742fd8033001622dc050804d001e154c02b847905b50076b6181bb01520d3c000943129a22d44026401780265b0c0dd8733270e008c000813d270214a4578800700ae029a006c023003a04f400b85f900c2003200ec733270e5c4a00bc13d002e029401c40178e660004010938700c1004e02580130c0e00560488006802700540098026802b004c0118001002a0a543be80ee802b000400985bf0b7232dc02c80170812100c0298003014a09ec012810f06fe288400a801d1ad60c3c23c8646804b000465b84090806004c0118003004a00b629488b48027008c39986a5002600b409e40138e66004c016c0570c15004e00085b90d261a9404c80810b7e146c03a8013082e34a401a801700a652544a4802d0a8e01bc06e402d8b7216fc28d807500021a4c35280990102004c20b8d29006a52544a4807d002e014c01180030cfe11e4253854100be1ec406d82cd12062c8402485910faa216c42f80ed0fca5b4443191e6802716e42df851b00ea1a4c04086a50132014c399800108ce177420886ad01c613ac2a0805f005a004c14b8046805b034c13e4017804616fc2dc8733000211640398017005a1a4c352851b08ce04f403a85dd0822123c0d086ad0166347a016c017004f) (ReplayFast.packedGroup 3 0x879b0006001c18c82fb0009001e00580010006001c068879b020600340158009051e09ea004c0010f36000c0039459020616b4036800f019e034400d800b0062163c0048013040e3bfc7818ef509e22f7c3df81491df21b4c0088f00802700043cd8003000e516408185ad00da003c06780d10036002c018858f00121e3c3c587e5109e0ec47ae8f6109e24ecc48081491eae3d7c008c405032622dc042400f8002000c3cd800701a2040c006802b001616b4036800908f213cc00880c5119e022a006cf231dde3cb4b8c95d48017000400180070b5a01b4068879b001200fca689431028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36826 : (runProg 6 (evenMask 217) (s36826,get4 s36826 0) p36826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h118 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R Z6985 u70 70),(R u1 Z3 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4947 u22 22) u76 76),(R (R Z7510 u88 88) u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6512,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3884,(R Z7084 u88 88),(R Z188 u76 76)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z5144 u112 112),Z7653,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2144,(R (R Z6036 u70 70) u82 82),Z2144,Z2144⟩,⟨Z3075,(R Z6656 u44 44),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u112 112),(R Z7192 u82 82),(R u65 Z441 65)⟩,⟨Z1412,(R Z5309 u112 112),(R Z7787 u44 44),Z1412⟩,⟨Z2327,(R Z6164 u118 118),Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z6760 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R Z4797 u22 22),(R Z7310 u88 88),Z688⟩,⟨Z1606,Z5487,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6310,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R Z6869 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R (R Z7014 u70 70) u118 118),(R u65 Z26 65)⟩,⟨Z950,(R (R (R Z4977 u26 26) u76 76) u90 90),(R (R Z7537 u88 88) u118 118),Z950⟩,⟨Z2003,(R Z5899 u88 88),Z2003,Z2003⟩,⟨(R u113 Z2947 113),(R Z6552 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R (R (R Z4065 u26 26) u76 76) u90 90),Z7110,Z249⟩,⟨Z1188,(R Z5197 u22 22),(R Z7673 u44 44),Z1188⟩,⟨Z2172,(R Z6071 u70 70),Z2172,Z2172⟩,⟨(R u116 Z3114 116),(R Z6687 u44 44),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4414 u26 26) u90 90),(R Z7219 u82 82),(R Z485 u26 26)⟩,⟨Z1452,(R (R (R Z5332 u22 22) u26 26) u90 90),(R Z7818 u44 44),Z1452⟩,⟨Z2354,(R Z6195 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3265 63),(R Z6795 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4834 u112 112),(R Z7360 u118 118),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5526 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6363 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3519,(R Z6894 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R Z7036 u70 70) u118 118),(R u1 Z44 1)⟩,⟨Z982,(R Z5050 u76 76),(R (R Z7557 u44 44) u88 88),Z982⟩,⟨(R (R Z2054 u38 38) u56 56),Z5984,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z2990 u26 26),Z6587,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4204,Z7139,(R u79 Z341 79)⟩,⟨Z1280,(R (R Z5229 u26 26) u90 90),Z7717,Z1280⟩,⟨Z2188,(R Z6099 u70 70),Z2188,Z2188⟩,⟨(R u127 Z3166 127),(R Z6720 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4735 u22 22) u76 76),(R Z7251 u82 82),(R u79 Z550 79)⟩,⟨Z1497,(R Z5366 u22 22),(R (R Z7848 u44 44) u118 118),Z1497⟩,⟨(R u102 Z2392 102),(R Z6219 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3323,Z6821,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),Z4887,(R (R Z7406 u44 44) u88 88),(R u79 Z747 79)⟩,⟨(R u36 Z1774 36),(R (R Z5565 u26 26) u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z6398 u88 88),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,⟨Z3579,(R (R Z6916 u70 70) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,Z7056,(R u65 Z117 65)⟩,⟨Z1052,(R Z5082 u22 22),Z7622,Z1052⟩,⟨Z2110,(R Z6011 u44 44),Z2110,Z2110⟩,⟨(R u63 Z3023 63),(R Z6623 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z397,(R Z4282 u22 22),Z7159,Z397⟩,⟨Z1376,(R Z5264 u112 112),(R Z7754 u44 44),Z1376⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨Z3210,Z6742,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4771,(R Z7272 u82 82),(R u15 Z622 15)⟩,⟨Z1546,(R (R Z5414 u22 22) u112 112),Z1546,Z1546⟩,⟨(R u49 Z2509 49),Z6260,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z6846 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z764 15),(R Z4922 u76 76),(R (R Z7481 u44 44) u118 118),(R u15 Z764 15)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5604 u112 112),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R Z2750 u118 118),Z6454,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3635,(R (R (R Z6954 u44 44) u70 70) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R (R Z6996 u44 44) u70 70),(R u1 Z8 1)⟩,⟨Z917,(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z7521 u88 88),Z917⟩,⟨(R u102 Z1961 102),(R Z5839 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u120 (R u116 Z2902 116) 120),(R Z6526 u118 118),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3992,(R Z7088 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1136,(R Z5174 u112 112),(R Z7658 u118 118),Z1136⟩,⟨Z2154,(R Z6050 u70 70),Z2154,Z2154⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6668 u118 118),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4376 u26 26) u90 90),(R (R Z7202 u82 82) u88 88),(R u65 Z450 65)⟩,⟨(R Z1418 u26 26),(R Z5315 u22 22),Z7797,(R Z1418 u26 26)⟩,⟨Z2339,(R Z6170 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3252 127),Z6767,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R Z4809 u112 112),Z7332,Z694⟩,⟨Z1631,(R Z5505 u112 112),Z1631,Z1631⟩,⟨(R u113 Z2538 113),Z6323,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z6874 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R Z7018 u70 70),(R u65 Z31 65)⟩,⟨Z965,(R Z4989 u76 76),(R Z7542 u88 88),Z965⟩,⟨Z2015,Z5959,Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6563 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4114 u76 76),Z7114,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1204 u22 22) u56 56),(R (R Z5204 u22 22) u112 112),(R Z7678 u44 44),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2176,(R Z6080 u70 70),Z2176,Z2176⟩,⟨(R u63 Z3127 63),(R Z6696 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4420 u26 26) u90 90),(R Z7229 u82 82),(R Z507 u76 76)⟩,⟨Z1478,(R (R (R (R Z5336 u22 22) u26 26) u90 90) u112 112),(R Z7823 u44 44),Z1478⟩,⟨Z2361,(R Z6200 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3271 63),(R Z6799 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4852,Z7377,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5531 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6370 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3539,(R (R Z6899 u70 70) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7040 u82 82),(R u65 Z70 65)⟩,⟨(R Z995 u52 52),(R (R Z5059 u26 26) u90 90),(R Z7563 u88 88),(R Z995 u52 52)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5994,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z2997,Z6598,Z2997,Z2997⟩⟩,⟨⟨Z349,Z4236,Z7144,Z349⟩,⟨(R Z1286 u90 90),Z5236,Z7735,(R Z1286 u90 90)⟩,⟨(R Z2211 u44 44),(R Z6104 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3185,(R Z6725 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),(R Z4744 u76 76),(R Z7256 u82 82),(R u79 Z557 79)⟩,⟨Z1504,(R Z5371 u22 22),Z1504,Z1504⟩,⟨Z2401,(R (R Z6228 u82 82) u118 118),Z2401,Z2401⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),Z4897,Z7446,(R u79 Z751 79)⟩,⟨Z1809,(R (R Z5570 u26 26) u90 90),Z1809,Z1809⟩,⟨Z2700,Z6410,Z2700,Z2700⟩,⟨Z3591,(R (R Z6927 u44 44) u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7062,(R u65 Z128 65)⟩,⟨Z1059,(R Z5087 u22 22),(R Z7632 u118 118),Z1059⟩,⟨Z2116,Z6016,Z2116,Z2116⟩,⟨(R u63 Z3037 63),Z6631,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4292 u22 22),(R (R Z7165 u44 44) u118 118),(R (R Z403 u70 70) u88 88)⟩,⟨Z1389,Z5286,(R Z7759 u44 44),Z1389⟩,⟨(R (R Z2289 u100 100) u112 112),Z6143,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3219,Z6747,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z646 79),(R Z4780 u112 112),(R Z7277 u82 82),(R u79 Z646 79)⟩,⟨Z1550,(R (R Z5420 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u49 Z2514 49),Z6272,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z6855,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),(R Z4929 u76 76),(R Z7494 u88 88),(R u15 Z768 15)⟩,⟨Z1891,(R Z5628 u112 112),Z1891,Z1891⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6462,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3642,(R Z6964 u70 70),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R (R Z7004 u44 44) u70 70),(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z7525 u88 88),Z935⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5853 u112 112),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u49 Z2917 49),Z6538,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4000,(R (R Z7093 u88 88) u118 118),(R u1 Z199 1)⟩,⟨Z1168,Z5185,Z7663,Z1168⟩,⟨Z2164,(R Z6056 u70 70),Z2164,Z2164⟩,⟨Z3100,(R Z6674 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z460,(R (R Z4391 u26 26) u90 90),(R (R Z7206 u82 82) u88 88),Z460⟩,⟨Z1438,(R Z5321 u22 22),(R Z7803 u44 44),Z1438⟩,⟨Z2343,(R (R Z6178 u82 82) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z6774 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,(R (R Z4815 u26 26) u90 90),Z7336,Z704⟩,⟨(R Z1653 u88 88),(R (R Z5514 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2546 49),Z6334,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,Z6880,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7023 u70 70),(R u1 Z36 1)⟩,⟨Z970,(R Z5011 u76 76),(R (R Z7547 u44 44) u88 88),Z970⟩,⟨Z2027,(R Z5964 u82 82),Z2027,Z2027⟩,⟨Z2966,Z6568,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),Z4172,Z7128,(R u15 Z309 15)⟩,⟨Z1247,Z5211,Z7684,Z1247⟩,⟨Z2180,(R (R Z6084 u44 44) u70 70),Z2180,Z2180⟩,⟨(R u127 Z3151 127),(R Z6711 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4636 u112 112),(R (R Z7233 u44 44) u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,(R Z5344 u22 22),Z7829,Z1482⟩,⟨(R Z2370 u38 38),(R Z6207 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3294 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4858,Z7387,(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),(R (R Z5537 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z6382 u44 44) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R (R Z6907 u70 70) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R Z7045 u82 82),(R u1 Z92 1)⟩,⟨(R u116 Z1016 116),Z5068,Z7590,(R u116 Z1016 116)⟩,⟨Z2095,Z5999,Z2095,Z2095⟩,⟨Z3008,Z6607,Z3008,Z3008⟩⟩,⟨⟨Z365,(R Z4256 u22 22),(R Z7150 u118 118),Z365⟩,⟨Z1349,Z5246,Z7742,Z1349⟩,⟨Z2218,(R Z6114 u88 88),Z2218,Z2218⟩,⟨Z3192,(R Z6730 u70 70),Z3192,Z3192⟩⟩,⟨⟨Z579,(R (R Z4754 u26 26) u90 90),(R (R Z7263 u82 82) u118 118),Z579⟩,⟨Z1529,(R Z5398 u22 22),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3373,Z6835,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4905 u22 22) u76 76),(R Z7451 u118 118),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),Z6426,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R Z6940 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7067,Z141⟩,⟨Z1072,(R (R Z5104 u26 26) u90 90),Z7644,Z1072⟩,⟨Z2131,Z6026,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z6636 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4310 u22 22),(R (R Z7174 u82 82) u88 88),(R u1 Z408 1)⟩,⟨Z1394,Z5291,Z7765,Z1394⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6150 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3226,(R Z6751 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4785 u22 22) u26 26) u90 90),(R Z7282 u82 82),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5429 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z6859,Z3437,Z3437⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4936 u76 76),(R Z7501 u88 88),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1896 u38 38),(R Z5728 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),Z6472,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3652,(R Z6972 u70 70),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R Z7009 u70 70),(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z4972 u26 26) u76 76) u90 90),(R Z7530 u88 88),Z940⟩,⟨Z1989,(R Z5865 u112 112),Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4056 u76 76),Z7106,(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),Z5192,(R Z7668 u44 44),(R Z1177 u88 88)⟩,⟨Z2168,(R Z6063 u70 70),Z2168,Z2168⟩,⟨Z3109,(R (R Z6682 u44 44) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z481,(R (R Z4404 u26 26) u90 90),(R (R (R Z7210 u44 44) u82 82) u88 88),Z481⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5326 u22 22),(R Z7808 u44 44),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2348,(R Z6186 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z6787,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,(R (R (R Z4822 u26 26) u90 90) u112 112),Z7355,Z713⟩,⟨(R Z1657 u88 88),(R (R Z5520 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6350 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,(R Z6889 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R (R (R Z7029 u44 44) u70 70) u118 118),(R u1 Z40 1)⟩,⟨Z975,(R Z5037 u76 76),(R (R Z7552 u44 44) u88 88),Z975⟩,⟨(R u36 Z2035 36),(R Z5974 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2986,Z6580,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),Z4196,(R Z7132 u44 44),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z5223 u26 26) u90 90),Z7696,(R Z1260 u26 26)⟩,⟨Z2184,(R (R Z6094 u70 70) u118 118),Z2184,Z2184⟩,⟨(R u127 Z3162 127),(R Z6715 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4678 u112 112),(R (R Z7243 u44 44) u82 82),(R u15 Z518 15)⟩,⟨Z1493,(R Z5351 u22 22),(R Z7836 u44 44),Z1493⟩,⟨Z2381,(R (R Z6214 u44 44) u82 82),Z2381,Z2381⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4882,(R Z7399 u88 88),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5560 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6388 u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,⟨Z3561,(R (R Z6911 u70 70) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z7049 u82 82),(R u1 Z103 1)⟩,⟨Z1038,(R (R (R Z5074 u22 22) u26 26) u90 90),(R Z7600 u44 44),Z1038⟩,⟨Z2105,Z6006,Z2105,Z2105⟩,⟨(R Z3015 u90 90),(R Z6612 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z372,(R Z4264 u22 22),Z7154,Z372⟩,⟨Z1369,Z5256,Z7748,Z1369⟩,⟨Z2229,Z6131,Z2229,Z2229⟩,⟨Z3197,Z6737,Z3197,Z3197⟩⟩,⟨⟨(R Z590 u44 44),Z4766,(R (R Z7267 u44 44) u82 82),(R Z590 u44 44)⟩,⟨Z1536,(R (R Z5404 u22 22) u112 112),Z1536,Z1536⟩,⟨(R Z2476 u44 44),Z6246,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3380,Z6841,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),(R Z4916 u76 76),(R Z7469 u44 44),(R u15 Z760 15)⟩,⟨(R u36 Z1825 36),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),Z6436,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R (R Z6948 u70 70) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3879,Z7078,(R u36 Z161 36)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5110 u26 26) u90 90),Z7648,(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2136,(R Z6031 u70 70),Z2136,Z2136⟩,⟨(R u127 Z3062 127),Z6651,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z429,(R (R Z4315 u26 26) u90 90),(R Z7181 u82 82),Z429⟩,⟨Z1402,(R Z5299 u112 112),(R Z7777 u44 44),Z1402⟩,⟨Z2316,Z6156,Z2316,Z2316⟩,⟨(R u63 Z3233 63),(R Z6756 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R Z4792 u22 22),(R (R Z7288 u82 82) u118 118),Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5439 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6292,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z6864 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4940 u22 22) u76 76),(R Z7505 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5819 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6488 u118 118),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3661,(R (R Z6977 u44 44) u70 70),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z6987 u44 44) u70 70),(R u1 Z4 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4948 u22 22) u76 76) u112 112),(R Z7511 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1951 102),(R Z5833 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2850 127),(R Z6514 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3885,(R Z7085 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R Z5168 u112 112),Z7654,Z1129⟩,⟨Z2145,(R Z6038 u70 70),Z2145,Z2145⟩,⟨Z3084,Z6659,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4369 u26 26) u90 90),(R Z7195 u82 82),(R u65 Z446 65)⟩,⟨Z1413,Z5312,(R (R Z7789 u44 44) u118 118),Z1413⟩,⟨Z2328,Z6166,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R Z4798 u22 22),(R Z7313 u88 88),Z689⟩,⟨Z1617,Z5498,Z1617,Z1617⟩,⟨(R u113 Z2534 113),Z6311,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z6870,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7015 u70 70),(R u65 Z27 65)⟩,⟨Z951,(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z7538 u88 88),Z951⟩,⟨Z2004,(R Z5935 u44 44),Z2004,Z2004⟩,⟨(R u113 Z2952 113),Z6555,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4067 u26 26) u76 76) u90 90),Z7111,(R Z268 u22 22)⟩,⟨Z1190,(R Z5200 u22 22),Z7674,Z1190⟩,⟨Z2173,(R Z6075 u70 70),Z2173,Z2173⟩,⟨(R u116 Z3115 116),(R Z6688 u44 44),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z492,(R (R Z4415 u26 26) u90 90),(R (R Z7222 u44 44) u82 82),Z492⟩,⟨Z1469,(R (R (R Z5333 u22 22) u26 26) u90 90),Z7819,Z1469⟩,⟨Z2355,(R Z6196 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3267 63),(R Z6796 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4836,Z7361,(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5527 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6364 u88 88),Z2594,Z2594⟩,⟨Z3522,(R Z6895 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R Z7037 u82 82),(R u1 Z45 1)⟩,⟨Z984,(R (R Z5052 u76 76) u112 112),(R (R (R Z7559 u44 44) u88 88) u118 118),Z984⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5990,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R Z2991 u26 26),Z6588,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4224,(R Z7140 u44 44),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5231 u26 26) u90 90) u112 112),(R Z7723 u44 44),(R Z1282 u90 90)⟩,⟨Z2189,(R Z6100 u70 70),Z2189,Z2189⟩,⟨Z3175,(R Z6721 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R Z7252 u44 44) u82 82),(R u79 Z551 79)⟩,⟨Z1499,(R Z5367 u22 22),(R Z7851 u118 118),Z1499⟩,⟨Z2393,(R Z6220 u82 82),Z2393,Z2393⟩,⟨Z3324,Z6822,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),Z4888,Z7422,(R u79 Z748 79)⟩,⟨Z1783,(R (R Z5566 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u116 Z2688 116),(R Z6399 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3582,(R Z6920 u70 70),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z7058,(R u65 Z118 65)⟩,⟨Z1053,(R Z5083 u22 22),(R Z7623 u44 44),Z1053⟩,⟨Z2112,(R Z6012 u44 44),Z2112,Z2112⟩,⟨(R u63 Z3024 63),Z6626,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4284 u22 22),(R Z7161 u118 118),(R (R Z400 u70 70) u88 88)⟩,⟨Z1381,Z5266,Z7755,Z1381⟩,⟨Z2240,Z6138,Z2240,Z2240⟩,⟨Z3213,(R Z6743 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z633 15),Z4773,(R (R Z7273 u44 44) u82 82),(R u15 Z633 15)⟩,⟨(R Z1547 u90 90),(R Z5417 u22 22),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2510 49),Z6266,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3413,Z6847,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z7482 u44 44),(R u15 Z765 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5606,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6456,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3637,(R (R Z6955 u70 70) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z6997 u70 70),(R u1 Z9 1)⟩,⟨Z922,(R Z4958 u76 76),(R Z7522 u88 88),Z922⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5843 u112 112),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),Z6534,(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z3993 u26 26) u90 90),(R Z7089 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1153,Z5177,Z7659,Z1153⟩,⟨Z2155,(R Z6051 u70 70),Z2155,Z2155⟩,⟨(R (R Z3096 u44 44) u52 52),Z6670,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4378 u26 26) u90 90),(R (R Z7203 u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1425,(R Z5316 u22 22),(R Z7798 u44 44),Z1425⟩,⟨Z2340,(R Z6172 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3253 127),Z6769,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4812,Z7333,Z695⟩,⟨Z1644,(R (R Z5509 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2539 113),Z6328,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3491,(R (R Z6876 u44 44) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R (R Z7020 u70 70) u118 118),(R u65 Z32 65)⟩,⟨Z966,(R Z4990 u76 76),(R (R Z7544 u88 88) u118 118),Z966⟩,⟨Z2016,Z5960,Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R Z6564 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4124,(R Z7116 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5206 u22 22),(R (R Z7680 u44 44) u118 118),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2177,(R (R Z6081 u44 44) u70 70),Z2177,Z2177⟩,⟨(R u63 Z3128 63),Z6699,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4440,(R Z7230 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,(R (R (R Z5338 u22 22) u26 26) u90 90),(R (R Z7825 u44 44) u118 118),Z1479⟩,⟨Z2364,(R Z6202 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R Z6800 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4854,(R Z7378 u44 44),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5534 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6371 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3546,(R Z6900 u70 70),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3806,(R Z7041 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1004,Z5062,(R (R Z7566 u88 88) u118 118),Z1004⟩,⟨Z2083,Z5995,Z2083,Z2083⟩,⟨Z3002,Z6599,Z3002,Z3002⟩⟩,⟨⟨Z353,(R Z4240 u112 112),Z7145,Z353⟩,⟨Z1287,Z5239,(R Z7736 u44 44),Z1287⟩,⟨(R Z2212 u44 44),Z6106,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3188,(R (R Z6726 u44 44) u70 70),Z3188,Z3188⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4747 u76 76) u112 112),(R Z7258 u82 82),(R Z562 u76 76)⟩,⟨Z1510,(R Z5372 u22 22),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,(R Z6827 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),(R Z4899 u112 112),Z7447,(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R (R Z5571 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2701 49),Z6412,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R Z6928 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R Z7063 u44 44),(R u65 Z129 65)⟩,⟨Z1064,(R (R Z5088 u26 26) u90 90),Z7633,Z1064⟩,⟨Z2121,(R Z6022 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6632,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4296 u22 22),(R Z7166 u44 44),(R Z404 u88 88)⟩,⟨Z1390,Z5287,(R (R Z7761 u44 44) u118 118),Z1390⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6144,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3222,(R Z6748 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),Z4782,(R (R Z7278 u44 44) u82 82),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),(R (R Z5423 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2515 49),(R Z6274 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,Z6856,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),(R Z4931 u76 76),(R Z7495 u88 88),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R Z5639 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6464,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3647,(R (R Z6966 u44 44) u70 70),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R Z7005 u70 70),(R u65 Z19 65)⟩,⟨Z936,(R (R (R Z4967 u26 26) u76 76) u90 90),(R (R Z7526 u44 44) u88 88),Z936⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5856,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R Z7094 u88 88),(R u1 Z200 1)⟩,⟨Z1171,Z5186,(R Z7665 u118 118),Z1171⟩,⟨Z2165,(R Z6058 u70 70),Z2165,Z2165⟩,⟨(R u116 Z3105 116),(R Z6675 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z466,(R (R Z4392 u26 26) u90 90),(R (R Z7207 u82 82) u88 88),Z466⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5322 u22 22),Z7804,(R (R Z1441 u76 76) u90 90)⟩,⟨Z2344,(R (R Z6180 u82 82) u88 88),Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6775,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,(R (R Z4818 u26 26) u90 90),(R Z7338 u44 44),Z707⟩,⟨(R Z1654 u88 88),(R (R Z5515 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2547 49),Z6336,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z6883 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R Z7025 u70 70) u118 118),(R u1 Z37 1)⟩,⟨Z971,(R (R Z5032 u76 76) u112 112),(R Z7548 u88 88),Z971⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨Z2971,Z6571,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z314 15),(R Z4176 u112 112),Z7129,(R u15 Z314 15)⟩,⟨(R Z1256 u26 26),(R Z5218 u112 112),(R Z7687 u118 118),(R Z1256 u26 26)⟩,⟨Z2181,(R Z6086 u70 70),Z2181,Z2181⟩,⟨(R u127 Z3152 127),(R Z6712 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4656,(R Z7234 u82 82),Z512⟩,⟨Z1483,(R Z5346 u22 22),(R Z7832 u118 118),Z1483⟩,⟨(R Z2372 u38 38),(R Z6210 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6805 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4878,(R Z7388 u44 44),(R u15 Z737 15)⟩,⟨(R u102 Z1755 102),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2634 113),(R (R Z6384 u44 44) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,(R (R Z6908 u70 70) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R Z7046 u82 82),(R u1 Z100 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5069 u112 112),(R Z7592 u44 44),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2096,Z6000,Z2096,Z2096⟩,⟨Z3012,(R Z6609 u44 44),Z3012,Z3012⟩⟩,⟨⟨Z366,(R (R (R Z4258 u22 22) u26 26) u90 90),Z7151,Z366⟩,⟨Z1363,Z5247,(R Z7743 u44 44),Z1363⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨Z3194,(R Z6731 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z587 u44 44),Z4761,(R Z7264 u82 82),(R Z587 u44 44)⟩,⟨Z1530,(R (R Z5399 u22 22) u112 112),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6240 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z6838,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R Z4906 u76 76),Z7452,(R u79 Z757 79)⟩,⟨Z1817,(R (R Z5579 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6428,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R (R Z6941 u44 44) u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z158,Z3868,Z7070,Z158⟩,⟨Z1074,(R (R Z5107 u26 26) u90 90),Z7645,Z1074⟩,⟨Z2133,Z6027,Z2133,Z2133⟩,⟨(R u127 Z3056 127),Z6639,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4312 u22 22),(R Z7176 u82 82),(R u1 Z414 1)⟩,⟨Z1399,(R Z5294 u112 112),(R Z7768 u118 118),Z1399⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6151 u44 44),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3227 u118 118),(R Z6752 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4786 u22 22),(R (R Z7283 u44 44) u82 82),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5430 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6288 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z6861 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4937 u22 22) u76 76),(R Z7502 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z5731,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6474 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,(R Z6973 u70 70),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z7010 u70 70),(R u65 Z23 65)⟩,⟨Z941,(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z7532 u88 88),Z941⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z6548,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4058 u22 22) u76 76),Z7107,(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5193 u22 22),Z7669,(R Z1179 u88 88)⟩,⟨Z2169,(R Z6064 u70 70),Z2169,Z2169⟩,⟨(R u116 Z3111 116),(R (R Z6683 u44 44) u118 118),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4406 u26 26) u90 90) u112 112),(R (R Z7211 u82 82) u88 88),(R Z482 u26 26)⟩,⟨(R Z1445 u76 76),(R (R (R Z5327 u22 22) u26 26) u90 90),(R (R Z7810 u44 44) u118 118),(R Z1445 u76 76)⟩,⟨Z2349,(R Z6188 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3261 127),(R Z6788 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,(R (R Z4824 u26 26) u90 90),Z7356,Z716⟩,⟨Z1659,(R (R Z5521 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R Z6354 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3512,(R Z6891 u70 70),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7030 u44 44) u70 70),(R u1 Z41 1)⟩,⟨Z976,(R Z5041 u76 76),(R Z7553 u88 88),Z976⟩,⟨(R u36 Z2037 36),(R Z5976 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2987 u26 26),(R Z6582 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4197 u26 26) u90 90),(R Z7135 u118 118),(R u79 Z334 79)⟩,⟨Z1273,(R (R Z5224 u26 26) u90 90),(R Z7700 u44 44),Z1273⟩,⟨Z2185,(R (R Z6095 u70 70) u118 118),Z2185,Z2185⟩,⟨(R u127 Z3163 127),(R Z6716 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4680 u112 112),(R Z7248 u82 82),(R u15 Z519 15)⟩,⟨Z1494,(R Z5352 u22 22),(R Z7838 u118 118),Z1494⟩,⟨(R u102 Z2382 102),(R (R Z6215 u44 44) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3318,Z6818,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4883,(R Z7400 u88 88),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R (R Z5561 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z6394 u88 88) u118 118),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,⟨Z3572,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R (R Z7051 u82 82) u118 118),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R Z5075 u22 22),Z7604,(R Z1046 u22 22)⟩,⟨Z2107,Z6007,Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z6614,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z375,(R Z4268 u22 22),(R Z7156 u118 118),Z375⟩,⟨Z1370,Z5260,(R Z7749 u44 44),Z1370⟩,⟨Z2230,Z6132,Z2230,Z2230⟩,⟨Z3200,Z6738,Z3200,Z3200⟩⟩,⟨⟨(R Z591 u44 44),Z4767,(R Z7268 u82 82),(R Z591 u44 44)⟩,⟨Z1540,(R (R Z5408 u22 22) u112 112),Z1540,Z1540⟩,⟨(R Z2477 u44 44),Z6254,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,Z6842,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4917 u76 76) u112 112),Z7470,(R u15 Z761 15)⟩,⟨(R u36 Z1831 36),(R (R Z5586 u26 26) u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2743 113),(R Z6444 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R (R Z6949 u70 70) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z162,Z3880,(R Z7080 u118 118),Z162⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R Z5111 u26 26) u90 90) u112 112),(R Z7650 u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2141,(R Z6032 u70 70),Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6652,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4316 u26 26) u90 90),(R (R Z7183 u44 44) u82 82),(R u65 Z434 65)⟩,⟨Z1403,Z5302,Z7778,Z1403⟩,⟨Z2318,(R Z6161 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6757 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z676,(R Z4793 u22 22),(R Z7289 u82 82),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5442,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6294 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z6865,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4941 u22 22) u76 76),(R Z7506 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5824 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6490,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3665,(R Z6978 u70 70),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R Z6993 u70 70),(R u1 Z5 1)⟩,⟨(R Z887 u22 22),(R (R Z4950 u22 22) u76 76),(R (R Z7517 u44 44) u88 88),(R Z887 u22 22)⟩,⟨(R u102 Z1952 102),(R Z5834 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2852 127),(R Z6516 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z190 u100 100),(R Z3976 u76 76),(R Z7086 u88 88),(R Z190 u100 100)⟩,⟨Z1130,Z5171,(R Z7655 u44 44),Z1130⟩,⟨Z2146,(R Z6042 u70 70),Z2146,Z2146⟩,⟨(R (R Z3092 u44 44) u52 52),Z6660,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4370 u26 26) u90 90),(R (R Z7197 u44 44) u82 82),(R u65 Z447 65)⟩,⟨Z1414,(R (R (R Z5313 u22 22) u26 26) u90 90),(R Z7790 u44 44),Z1414⟩,⟨Z2331,Z6167,Z2331,Z2331⟩,⟨(R u127 Z3250 127),(R Z6763 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z4799 u26 26) u90 90),(R (R Z7315 u44 44) u88 88),Z690⟩,⟨Z1629,(R Z5499 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z6312,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z6872 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7016 u70 70),(R u65 Z28 65)⟩,⟨Z960,(R Z4980 u76 76),(R Z7539 u88 88),Z960⟩,⟨Z2006,Z5938,Z2006,Z2006⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7112,(R (R Z270 u22 22) u38 38)⟩,⟨Z1199,(R Z5201 u22 22),(R Z7676 u118 118),Z1199⟩,⟨Z2174,(R Z6078 u70 70),Z2174,Z2174⟩,⟨(R u116 Z3117 116),(R Z6694 u118 118),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z503,(R (R Z4416 u26 26) u90 90),(R Z7226 u82 82),Z503⟩,⟨Z1470,(R (R (R Z5334 u22 22) u26 26) u90 90),(R Z7821 u118 118),Z1470⟩,⟨Z2358,(R Z6198 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R Z6797 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4837,(R Z7372 u44 44),(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6366 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R (R Z6896 u44 44) u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R Z7038 u82 82),(R u65 Z63 65)⟩,⟨Z987,(R (R Z5053 u76 76) u112 112),(R (R Z7560 u44 44) u88 88),Z987⟩,⟨(R u102 Z2060 102),Z5991,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2992,(R Z6595 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),Z4228,Z7141,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R Z5233 u26 26) u90 90),(R (R Z7725 u44 44) u118 118),(R Z1283 u90 90)⟩,⟨Z2203,(R Z6102 u82 82),Z2203,Z2203⟩,⟨Z3177,(R Z6723 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4738 u76 76),(R Z7253 u82 82),(R u79 Z555 79)⟩,⟨Z1500,(R Z5368 u22 22),Z1500,Z1500⟩,⟨(R u102 Z2394 102),(R (R Z6226 u82 82) u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4894 u112 112),(R Z7429 u44 44),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5567 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z6400 u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,⟨Z3585,(R Z6925 u70 70),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,Z7059,(R u65 Z126 65)⟩,⟨Z1057,(R (R Z5084 u22 22) u112 112),(R Z7626 u44 44),Z1057⟩,⟨Z2113,Z6014,Z2113,Z2113⟩,⟨(R u63 Z3025 63),Z6627,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4286 u22 22),Z7162,(R Z401 u70 70)⟩,⟨Z1382,Z5267,(R Z7757 u118 118),Z1382⟩,⟨Z2241,Z6139,Z2241,Z2241⟩,⟨Z3215,Z6744,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z634 15),Z4776,(R Z7274 u82 82),(R u15 Z634 15)⟩,⟨(R Z1548 u90 90),(R (R Z5418 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2511 49),Z6267,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,Z6850,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R Z4924 u76 76),(R Z7490 u88 88),(R u15 Z766 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5607,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6458,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3639,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R (R Z6999 u70 70) u118 118),(R u1 Z12 1)⟩,⟨Z923,(R (R Z4962 u76 76) u112 112),(R Z7523 u88 88),Z923⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5846,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨Z194,(R (R Z3995 u26 26) u90 90),(R (R Z7090 u44 44) u88 88),Z194⟩,⟨Z1154,Z5182,Z7660,Z1154⟩,⟨Z2156,(R Z6052 u70 70),Z2156,Z2156⟩,⟨(R (R Z3097 u44 44) u52 52),Z6671,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z455,(R (R Z4380 u26 26) u90 90),(R (R Z7204 u82 82) u88 88),Z455⟩,⟨Z1427,(R Z5319 u22 22),(R Z7801 u118 118),Z1427⟩,⟨Z2341,(R Z6174 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z6770,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,(R (R Z4813 u26 26) u90 90),Z7334,Z697⟩,⟨Z1645,(R (R Z5510 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2540 113),(R Z6330 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z6877 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3747,(R Z7021 u70 70),(R u65 Z34 65)⟩,⟨Z967,(R (R Z5008 u76 76) u112 112),(R Z7545 u88 88),Z967⟩,⟨Z2024,(R Z5962 u82 82),Z2024,Z2024⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨Z300,(R (R Z4136 u26 26) u90 90),Z7117,Z300⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5207 u22 22),(R Z7681 u44 44),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2178,(R (R Z6082 u44 44) u70 70),Z2178,Z2178⟩,⟨(R u63 Z3136 63),Z6700,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4456 u112 112),(R Z7231 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,(R (R (R Z5339 u22 22) u26 26) u90 90),(R Z7826 u44 44),Z1480⟩,⟨Z2367,(R Z6203 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R (R Z6801 u44 44) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4855 u112 112),Z7382,(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5535 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6375 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3547,(R (R (R Z6903 u70 70) u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R Z7043 u82 82),Z88⟩,⟨(R u116 Z1005 116),Z5065,Z7577,(R u116 Z1005 116)⟩,⟨Z2084,Z5996,Z2084,Z2084⟩,⟨Z3003,Z6600,Z3003,Z3003⟩⟩,⟨⟨Z356,Z4252,(R Z7147 u44 44),Z356⟩,⟨Z1341,(R Z5243 u112 112),(R Z7739 u118 118),Z1341⟩,⟨(R Z2214 u44 44),Z6108,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3189,(R Z6727 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z568,(R Z4749 u76 76),(R (R Z7260 u44 44) u82 82),Z568⟩,⟨Z1516,(R Z5390 u22 22),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z6828,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R Z4900 u112 112),(R Z7448 u44 44),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2705 49),Z6416,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,(R Z6931 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7064,(R u65 Z130 65)⟩,⟨Z1070,(R (R Z5102 u26 26) u90 90),Z7642,Z1070⟩,⟨Z2125,(R Z6023 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z6634 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4298 u22 22) u112 112),(R Z7168 u118 118),(R (R Z405 u70 70) u88 88)⟩,⟨Z1392,(R Z5288 u112 112),(R Z7762 u44 44),Z1392⟩,⟨(R (R Z2291 u76 76) u112 112),Z6147,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3224 u118 118),(R Z6749 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4783,(R Z7279 u82 82),(R u79 Z648 79)⟩,⟨(R Z1552 u90 90),(R (R Z5424 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2518 49),(R Z6276 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,Z6857,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4933 u76 76) u112 112),(R (R Z7496 u44 44) u88 88),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R Z5648 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6468,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3649,(R Z6970 u70 70),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R (R Z7007 u70 70) u118 118),(R u65 Z20 65)⟩,⟨Z937,(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z7527 u88 88),Z937⟩,⟨Z1977,(R Z5859 u112 112),Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4028,Z7101,(R u1 Z201 1)⟩,⟨Z1174,(R Z5188 u112 112),Z7666,Z1174⟩,⟨Z2166,(R Z6059 u70 70),Z2166,Z2166⟩,⟨(R u116 Z3106 116),(R Z6676 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z472,(R (R Z4396 u26 26) u90 90),(R (R Z7208 u82 82) u88 88),Z472⟩,⟨(R Z1442 u90 90),(R (R Z5323 u22 22) u112 112),(R Z7806 u118 118),(R Z1442 u90 90)⟩,⟨Z2345,(R Z6182 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z6779 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,(R (R Z4819 u26 26) u90 90),Z7339,Z709⟩,⟨Z1655,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1655,Z1655⟩,⟨(R u49 Z2548 49),(R Z6342 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R (R Z6884 u70 70) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7026 u70 70),(R u1 Z38 1)⟩,⟨Z972,(R Z5034 u76 76),(R (R Z7550 u88 88) u118 118),Z972⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨Z2976,Z6575,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z320 15),(R Z4190 u22 22),Z7130,(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),Z5221,(R Z7692 u44 44),(R Z1257 u26 26)⟩,⟨Z2182,(R Z6087 u70 70),Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z6713 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4660 u112 112),(R (R Z7236 u82 82) u118 118),(R u15 Z513 15)⟩,⟨Z1490,(R (R Z5348 u22 22) u112 112),(R Z7833 u44 44),Z1490⟩,⟨(R Z2373 u38 38),(R Z6211 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3297 127),Z6806,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4879 u112 112),(R (R Z7390 u44 44) u118 118),(R u15 Z741 15)⟩,⟨(R u102 Z1756 102),(R (R Z5540 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2635 113),(R Z6386 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R (R Z6909 u70 70) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R Z7047 u82 82),(R u1 Z101 1)⟩,⟨Z1023,Z5071,(R Z7595 u118 118),Z1023⟩,⟨Z2102,Z6002,Z2102,Z2102⟩,⟨(R Z3013 u90 90),(R Z6610 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z367,(R (R (R Z4260 u22 22) u26 26) u90 90),Z7152,Z367⟩,⟨Z1364,Z5251,(R Z7746 u118 118),Z1364⟩,⟨Z2223,Z6124,Z2223,Z2223⟩,⟨Z3195,(R Z6734 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z588 u44 44),Z4763,(R Z7265 u82 82),(R Z588 u44 44)⟩,⟨Z1534,(R Z5402 u22 22),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,Z6839,Z3376,Z3376⟩⟩,⟨⟨Z758,(R (R (R Z4907 u26 26) u76 76) u90 90),Z7464,Z758⟩,⟨(R u36 Z1819 36),(R (R Z5580 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2724,(R Z6430 u44 44),Z2724,Z2724⟩,⟨Z3617,(R Z6945 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3874,Z7075,(R u36 Z159 36)⟩,⟨Z1075,(R (R Z5108 u26 26) u90 90),Z7646,Z1075⟩,⟨Z2134,Z6028,Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z6640,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4313 u26 26) u90 90),(R Z7178 u82 82),(R u1 Z415 1)⟩,⟨Z1400,Z5297,(R Z7771 u44 44),Z1400⟩,⟨Z2295,(R Z6152 u44 44),Z2295,Z2295⟩,⟨(R Z3228 u118 118),(R Z6754 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4788 u22 22),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5431,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6290,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z6862,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u90 90),(R Z7503 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5748 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6476 u44 44),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3656,(R Z6975 u70 70),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7011 u44 44) u70 70),(R u65 Z24 65)⟩,⟨Z948,(R (R (R Z4974 u26 26) u76 76) u90 90),(R (R Z7534 u44 44) u88 88),Z948⟩,⟨Z2001,(R Z5871 u112 112),Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R Z6549 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4060 u22 22) u76 76),Z7108,(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5194 u22 22) u26 26) u90 90),(R Z7671 u118 118),(R Z1180 u88 88)⟩,⟨Z2170,(R Z6066 u70 70),Z2170,Z2170⟩,⟨(R u116 Z3112 116),(R (R Z6684 u44 44) u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4408 u26 26) u90 90) u112 112),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z483 u26 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5328 u22 22) u26 26) u90 90),(R Z7811 u44 44),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2351,(R Z6190 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R Z6793 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4825 u26 26) u90 90),(R Z7357 u44 44),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5524 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6358 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3514,(R Z6892 u70 70),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R Z7032 u70 70) u118 118),(R u1 Z42 1)⟩,⟨Z978,(R Z5046 u76 76),(R (R Z7555 u88 88) u118 118),Z978⟩,⟨Z2039,Z5980,Z2039,Z2039⟩,⟨(R Z2988 u26 26),(R Z6583 u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4199 u26 26) u90 90),Z7136,(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5227 u26 26) u90 90),(R Z7707 u44 44),Z1274⟩,⟨Z2186,(R (R Z6096 u70 70) u118 118),Z2186,Z2186⟩,⟨(R u127 Z3164 127),(R (R Z6717 u70 70) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4696 u112 112),(R Z7249 u82 82),(R u15 Z529 15)⟩,⟨Z1495,(R Z5362 u22 22),(R (R Z7844 u44 44) u118 118),Z1495⟩,⟨(R u102 Z2383 102),(R (R Z6216 u44 44) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3319,Z6819,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),Z4884,(R Z7403 u88 88),(R u79 Z745 79)⟩,⟨(R u36 Z1771 36),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2682 116),(R (R Z6395 u88 88) u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3575,(R (R Z6913 u70 70) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R Z7052 u82 82),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R Z5077 u22 22),Z7611,(R Z1048 u22 22)⟩,⟨Z2108,Z6008,Z2108,Z2108⟩,⟨(R Z3017 u90 90),Z6615,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z378,(R Z4270 u22 22),Z7157,Z378⟩,⟨Z1371,Z5261,(R Z7752 u118 118),Z1371⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨Z3201,Z6740,Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4768 u22 22),(R (R Z7270 u82 82) u118 118),Z618⟩,⟨Z1541,(R Z5411 u22 22),Z1541,Z1541⟩,⟨Z2478,Z6255,Z2478,Z2478⟩,⟨Z3397,(R Z6843 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4920 u76 76),Z7478,(R u15 Z762 15)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5587,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u113 Z2744 113),Z6446,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R (R Z6952 u70 70) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z173,Z3881,Z7081,Z173⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5113 u26 26) u90 90),Z7651,(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2142,(R (R Z6034 u70 70) u82 82),Z2142,Z2142⟩,⟨Z3068,(R Z6654 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R Z7184 u82 82),(R u65 Z437 65)⟩,⟨Z1404,(R Z5303 u112 112),Z7781,Z1404⟩,⟨Z2319,(R Z6162 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z6758 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z678,(R Z4794 u22 22),(R (R Z7292 u82 82) u118 118),Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5463,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6304,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z6867 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4944 u22 22) u76 76),(R (R Z7507 u44 44) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),Z5827,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2846 127),Z6492,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R (R Z6980 u70 70) u118 118),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R Z6994 u70 70),(R u1 Z6 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4951 u22 22) u76 76),(R Z7518 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1955 102),Z5838,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6520,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3984,(R Z7087 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1133,Z5173,Z7656,Z1133⟩,⟨Z2153,(R (R Z6046 u70 70) u88 88),Z2153,Z2153⟩,⟨(R Z3094 u44 44),(R Z6667 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4372 u26 26) u90 90),(R Z7198 u82 82),(R u65 Z449 65)⟩,⟨(R Z1416 u26 26),(R Z5314 u22 22),(R Z7792 u118 118),(R Z1416 u26 26)⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z6765 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,Z4805,Z7331,Z691⟩,⟨Z1630,(R Z5504 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2537 113),Z6318,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z6873,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,(R (R Z7017 u44 44) u70 70),(R u65 Z30 65)⟩,⟨Z964,(R (R Z4987 u76 76) u112 112),(R (R Z7541 u44 44) u88 88),Z964⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R u113 Z2955 113),(R Z6562 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4108 u76 76) u112 112),(R Z7113 u44 44),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),(R Z5202 u22 22),Z7677,(R Z1203 u22 22)⟩,⟨Z2175,(R Z6079 u70 70),Z2175,Z2175⟩,⟨Z3120,(R Z6695 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4419 u26 26) u90 90),(R Z7228 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R (R (R Z5335 u22 22) u26 26) u90 90),Z7822,Z1471⟩,⟨Z2360,(R Z6199 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z6798 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4851,Z7373,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6368 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3536,(R Z6897 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R Z7039 u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R Z994 u52 52),(R Z5057 u22 22),(R (R Z7562 u88 88) u118 118),(R Z994 u52 52)⟩,⟨(R u120 Z2066 120),Z5992,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2994,(R Z6596 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z346 79),Z4232,(R Z7143 u118 118),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R (R Z5234 u26 26) u90 90),Z7734,(R Z1285 u90 90)⟩,⟨Z2204,(R Z6103 u82 82),Z2204,Z2204⟩,⟨Z3183,(R Z6724 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z556 79),(R Z4740 u76 76),(R (R Z7255 u82 82) u118 118),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5369 u22 22) u112 112),Z1503,Z1503⟩,⟨(R Z2397 u112 112),(R (R Z6227 u82 82) u118 118),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3326,(R Z6824 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),Z4896,(R Z7439 u44 44),(R u79 Z750 79)⟩,⟨Z1808,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1808,Z1808⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6404,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3589,(R Z6926 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7061,(R u65 Z127 65)⟩,⟨Z1058,(R Z5086 u22 22),Z7629,Z1058⟩,⟨Z2115,Z6015,Z2115,Z2115⟩,⟨(R u63 Z3036 63),Z6628,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4288 u22 22),(R Z7163 u44 44),(R (R Z402 u70 70) u88 88)⟩,⟨Z1388,Z5285,Z7758,Z1388⟩,⟨Z2271,Z6140,Z2271,Z2271⟩,⟨Z3216,(R Z6746 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z645 79),Z4777,(R (R Z7276 u82 82) u118 118),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),(R (R Z5419 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2513 49),Z6270,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3418,(R Z6851 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),(R Z4926 u76 76),(R Z7491 u88 88),(R u15 Z767 15)⟩,⟨Z1871,Z5626,Z1871,Z1871⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6460,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3641,(R (R Z6958 u70 70) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R Z7002 u70 70),(R u1 Z15 1)⟩,⟨Z934,(R Z4965 u76 76),(R Z7524 u88 88),Z934⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z5849 u112 112),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2914 49),Z6536,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3996 u26 26) u90 90),(R Z7091 u88 88),(R u1 Z195 1)⟩,⟨Z1167,(R Z5183 u112 112),(R Z7662 u44 44),Z1167⟩,⟨Z2163,(R Z6054 u70 70),Z2163,Z2163⟩,⟨(R u116 Z3099 116),Z6672,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z459,(R (R Z4389 u26 26) u90 90),(R (R Z7205 u82 82) u88 88),Z459⟩,⟨Z1429,(R Z5320 u22 22),Z7802,Z1429⟩,⟨Z2342,(R Z6176 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z6772,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z703,(R (R Z4814 u26 26) u90 90),Z7335,Z703⟩,⟨Z1648,(R (R Z5513 u26 26) u90 90),Z1648,Z1648⟩,⟨Z2541,(R Z6332 u44 44),Z2541,Z2541⟩,⟨Z3495,(R Z6879 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3749,(R (R Z7022 u44 44) u70 70),Z35⟩,⟨Z969,(R Z5010 u76 76),(R Z7546 u88 88),Z969⟩,⟨Z2025,(R Z5963 u82 82),Z2025,Z2025⟩,⟨Z2965,Z6567,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z4164,(R Z7123 u44 44),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5208 u26 26) u90 90),(R Z7683 u118 118),Z1235⟩,⟨Z2179,(R (R Z6083 u44 44) u70 70),Z2179,Z2179⟩,⟨(R u63 Z3140 63),(R Z6710 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4634 u112 112),(R Z7232 u82 82),(R Z510 u90 90)⟩,⟨Z1481,(R Z5341 u22 22),(R Z7828 u118 118),Z1481⟩,⟨(R Z2369 u38 38),(R Z6204 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z6802 u88 88),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4857,(R Z7383 u44 44),(R u15 Z734 15)⟩,⟨(R u36 Z1727 36),(R (R Z5536 u26 26) u90 90),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2632 113),(R Z6378 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3551,(R (R Z6905 u70 70) u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R Z7044 u82 82),(R u1 Z91 1)⟩,⟨(R u116 Z1006 116),Z5067,Z7587,(R u116 Z1006 116)⟩,⟨Z2086,Z5998,Z2086,Z2086⟩,⟨Z3005,Z6603,Z3005,Z3005⟩⟩,⟨⟨Z359,(R Z4254 u22 22),Z7148,Z359⟩,⟨Z1343,Z5245,Z7740,Z1343⟩,⟨Z2217,Z6112,Z2217,Z2217⟩,⟨Z3191,(R (R Z6729 u70 70) u118 118),Z3191,Z3191⟩⟩,⟨⟨Z577,(R Z4750 u76 76),(R Z7261 u82 82),Z577⟩,⟨Z1528,(R Z5396 u22 22),Z1528,Z1528⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R Z6834 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),Z4903,Z7449,(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R Z5576 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),Z6423,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R Z6939 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R Z7066 u118 118),Z139⟩,⟨Z1071,(R (R Z5103 u26 26) u90 90),Z7643,Z1071⟩,⟨Z2130,(R Z6024 u118 118),Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R Z6635 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R (R Z4300 u22 22) u112 112),(R Z7172 u118 118),Z406⟩,⟨Z1393,Z5290,(R Z7764 u118 118),Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),Z6148,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3225 u118 118),(R (R Z6750 u82 82) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4784 u22 22),(R (R Z7281 u82 82) u118 118),(R u79 Z656 79)⟩,⟨Z1553,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z6858 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z792 79),(R Z4935 u76 76),(R Z7500 u88 88),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),(R Z5683 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6470,Z2806,Z2806⟩,⟨Z3651,(R Z6971 u70 70),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R Z7008 u70 70),(R u65 Z21 65)⟩,⟨Z939,(R (R (R Z4971 u26 26) u76 76) u90 90),(R (R Z7529 u88 88) u118 118),Z939⟩,⟨Z1978,(R Z5864 u112 112),Z1978,Z1978⟩,⟨(R u49 Z2927 49),Z6543,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4036 u112 112),(R Z7102 u44 44),(R u1 Z207 1)⟩,⟨(R Z1176 u88 88),(R Z5189 u112 112),Z7667,(R Z1176 u88 88)⟩,⟨Z2167,(R Z6062 u70 70),Z2167,Z2167⟩,⟨(R u116 Z3108 116),(R (R Z6681 u44 44) u118 118),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4400 u26 26) u90 90),(R (R Z7209 u82 82) u88 88),(R Z480 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5325 u22 22),Z7807,(R (R Z1443 u76 76) u90 90)⟩,⟨Z2347,(R Z6184 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6781,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,(R (R Z4820 u26 26) u90 90),(R Z7348 u44 44),Z710⟩,⟨(R Z1656 u88 88),(R (R Z5519 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),Z6348,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R (R Z6887 u70 70) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R (R Z7027 u44 44) u70 70),(R u1 Z39 1)⟩,⟨Z973,(R Z5035 u76 76),(R Z7551 u88 88),Z973⟩,⟨Z2030,Z5972,Z2030,Z2030⟩,⟨Z2977,Z6579,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),(R Z4192 u22 22),Z7131,(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R (R Z5222 u26 26) u90 90),Z7693,(R Z1259 u26 26)⟩,⟨Z2183,(R Z6088 u70 70),Z2183,Z2183⟩,⟨(R u127 Z3154 127),(R (R Z6714 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4672,(R Z7237 u82 82),(R u15 Z517 15)⟩,⟨Z1491,(R Z5350 u22 22),(R (R Z7835 u44 44) u118 118),Z1491⟩,⟨(R u102 Z2379 102),(R Z6212 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6813 u44 44),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4881,(R Z7391 u44 44),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R (R Z5541 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6387 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R (R Z6910 u70 70) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R (R Z7048 u44 44) u82 82),(R u1 Z102 1)⟩,⟨Z1037,(R Z5073 u22 22),Z7596,Z1037⟩,⟨Z2104,Z6003,Z2104,Z2104⟩,⟨(R Z3014 u90 90),(R Z6611 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z369,(R Z4262 u22 22),(R Z7153 u44 44),Z369⟩,⟨Z1366,(R Z5254 u112 112),Z7747,Z1366⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨Z3196,Z6736,Z3196,Z3196⟩⟩,⟨⟨(R Z589 u44 44),(R Z4764 u112 112),(R Z7266 u82 82),(R Z589 u44 44)⟩,⟨Z1535,(R Z5403 u22 22),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z6840,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R Z4910 u76 76),Z7467,(R u15 Z759 15)⟩,⟨(R u36 Z1822 36),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2738 113),(R Z6432 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R (R Z6947 u70 70) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3875,(R Z7077 u44 44),(R u36 Z160 36)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5109 u26 26) u90 90),(R Z7647 u44 44),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2135,(R Z6030 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6647 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4314 u26 26) u90 90),(R Z7180 u82 82),(R u1 Z426 1)⟩,⟨Z1401,Z5298,Z7772,Z1401⟩,⟨Z2300,Z6155,Z2300,Z2300⟩,⟨(R Z3229 u118 118),(R Z6755 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z669,(R Z4791 u22 22),(R (R Z7286 u44 44) u82 82),Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5432,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6291,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,Z6863,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4939 u22 22) u76 76),(R Z7504 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5749 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6486 u118 118),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3660,(R Z6976 u70 70),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7012 u70 70),(R u65 Z25 65)⟩,⟨Z949,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R Z7535 u88 88),Z949⟩,⟨Z2002,(R Z5879 u70 70),Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R Z6551 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4064 u76 76),Z7109,(R u65 Z239 65)⟩,⟨Z1187,(R Z5195 u22 22),Z7672,Z1187⟩,⟨Z2171,(R Z6070 u70 70),Z2171,Z2171⟩,⟨Z3113,(R Z6686 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4413 u26 26) u90 90),(R (R Z7214 u82 82) u88 88),(R Z484 u26 26)⟩,⟨Z1447,(R (R (R Z5329 u22 22) u26 26) u90 90),Z7814,Z1447⟩,⟨Z2352,(R Z6194 u82 82),Z2352,Z2352⟩,⟨Z3264,(R Z6794 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z719 u70 70),Z4827,Z7358,(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5525 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6362 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3517,(R Z6893 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7033 u70 70),(R u1 Z43 1)⟩,⟨Z981,(R (R Z5047 u76 76) u112 112),(R Z7556 u88 88),Z981⟩,⟨(R u36 Z2048 36),Z5982,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2989 u26 26),(R Z6584 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4200 u26 26) u90 90),Z7138,(R u79 Z340 79)⟩,⟨Z1277,(R (R Z5228 u26 26) u90 90),(R Z7713 u44 44),Z1277⟩,⟨Z2187,(R Z6098 u70 70),Z2187,Z2187⟩,⟨(R u127 Z3165 127),(R Z6719 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4734 u76 76),(R Z7250 u82 82),(R u15 Z531 15)⟩,⟨Z1496,(R Z5365 u22 22),(R Z7845 u44 44),Z1496⟩,⟨(R u102 Z2391 102),(R Z6218 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3321,Z6820,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z4885 u112 112),(R Z7405 u88 88),(R u79 Z746 79)⟩,⟨(R u36 Z1773 36),(R (R Z5564 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R Z6396 u88 88) u118 118),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,⟨Z3578,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R Z7054 u88 88),(R u65 Z116 65)⟩,⟨Z1051,(R Z5080 u22 22),Z7617,Z1051⟩,⟨Z2109,(R Z6010 u44 44),Z2109,Z2109⟩,⟨Z3018,Z6616,Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4272 u22 22),(R Z7158 u44 44),Z386⟩,⟨Z1375,Z5262,Z7753,Z1375⟩,⟨Z2237,Z6135,Z2237,Z2237⟩,⟨Z3209,Z6741,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4770 u26 26) u90 90),(R Z7271 u82 82),(R u15 Z621 15)⟩,⟨Z1542,(R (R Z5413 u22 22) u112 112),Z1542,Z1542⟩,⟨(R Z2479 u44 44),Z6256,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3403,Z6844,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4921 u22 22) u76 76),(R Z7479 u44 44),(R u15 Z763 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5601,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2745 113),Z6448,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R (R Z6953 u70 70) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z179,Z3883,(R Z7083 u88 88),Z179⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R Z5114 u26 26) u90 90),Z7652,(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2143,(R (R Z6035 u70 70) u82 82),Z2143,Z2143⟩,⟨Z3071,(R Z6655 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4340,(R (R Z7188 u82 82) u88 88),(R u65 Z440 65)⟩,⟨Z1411,(R Z5308 u112 112),(R Z7782 u44 44),Z1411⟩,⟨Z2326,(R Z6163 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z680,(R (R Z4795 u22 22) u112 112),(R Z7308 u88 88),Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5484 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6306,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,Z6868,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4946 u22 22) u76 76),(R Z7508 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z5828 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6507,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R Z6981 u70 70),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36826 ok36826)
