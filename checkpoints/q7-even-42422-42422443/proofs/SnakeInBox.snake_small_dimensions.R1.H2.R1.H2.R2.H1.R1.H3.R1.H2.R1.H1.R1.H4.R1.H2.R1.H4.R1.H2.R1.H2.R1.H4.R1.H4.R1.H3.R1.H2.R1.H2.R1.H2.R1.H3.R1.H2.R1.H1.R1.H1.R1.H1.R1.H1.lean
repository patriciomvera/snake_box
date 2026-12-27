import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 8560136018197622521894) (lf 90117)) (node (lf 6715398561535624495238) (lf 9298275998224501112872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211795902611) (lf 108864469516336) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 74772965359624) (lf 2039929) (lf 2039929))) (node (node (lf 92368171745412) (lf 95667980976156) (lf 891820483057057840) (lf 92368171745412)) (node (lf 131403384971407) (lf 9298122896727891165262) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 1044957722250641476) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023647) (lf 945832894810177548) (lf 2023647) (lf 2023647))) (node (node (lf 10537312389) (lf 136352327729216) (lf 97864320385074) (lf 10537312389)) (node (lf 138001260109995) (lf 1004384090159480844) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 115455969452114) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 972880883537641492) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 6862945485923151052828) (lf 909835983628353606) (lf 221207)) (node (lf 118211393151111) (lf 1004410480049553444) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 738665113464373256) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 1044925280483147812) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 12215148598) (lf 945847188998209574) (lf 1204363)) (node (lf 11342766245) (lf 1116998272247857216) (lf 11342766245) (lf 11342766245)) (node (lf 64327135158293) (lf 7248535600) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 1044909887589253128) (lf 8389615723) (lf 8389615723))) (node (node (lf 11476885643) (lf 113260972589096) (lf 111056849027120) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 8855419057754612645974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778331) (lf 122610043633734) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 738671709997269012) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143619751945) (lf 123159664394326) (lf 8560199080687033729084) (lf 18143619751945)) (node (lf 12685107373) (lf 118756651819020) (lf 12685107373) (lf 12685107373)) (node (lf 16040911047) (lf 127556167467100) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 891794097865015316) (lf 3424567) (lf 3424567))) (node (node (lf 1826967) (lf 7822284264148849655836) (lf 108859436662854) (lf 1826967)) (node (lf 7046995977) (lf 1044940127917113380) (lf 7046995977) (lf 7046995977)) (node (lf 62129722695729) (lf 882780298319101960) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408225) (lf 7748515306650433257508) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 8560136020396645777450) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 1135039059036438640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441748167) (lf 882810542942093372) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 6936714439023520940044) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5301723147) (lf 16107536496) (lf 14496464944) (lf 5301723147)) (node (lf 1351829) (lf 127558314950719) (lf 1351829) (lf 1351829)) (node (lf 876645) (lf 118760813355082) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 972870987932844052) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 981870486713761816) (lf 1044938474891575356) (lf 14698111123)) (node (lf 532543) (lf 1004410478975811604) (lf 532543) (lf 532543)) (node (lf 132506789404841) (lf 630578717843881992) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 1044953870738718740) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 9298167905236374257692) (lf 115456506216528) (lf 352291)) (node (lf 1654980) (lf 1004410480183771174) (lf 1654980) (lf 1654980)) (node (lf 7986913395) (lf 8560090965708674318344) (lf 7986913395) (lf 7986913395)) (node (lf 3342701) (lf 945846087204864036) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10134560903) (lf 11274616856) (lf 118758665060394) (lf 10134560903)) (node (lf 846771849111306380) (lf 9298113878533520130106) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 136354006221012) (lf 891820484734795844) (lf 136354006221012) (lf 136354006221012)) (node (lf 1056887) (lf 7748479264659274694668) (lf 1056887) (lf 1056887))) (node (node (lf 10403094675) (lf 116560447045686) (lf 909824989048946738) (lf 10403094675)) (node (lf 1581225) (lf 891787499385962504) (lf 1581225) (lf 1581225)) (node (lf 1892515) (lf 14966030416) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 81371645476884) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663780156267462668) (lf 954876376337989656) (lf 972892981386952772) (lf 85837127663780156267462668)) (node (lf 614467) (lf 1044957719029415956) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 972858892499451912) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 747687705345048612) (lf 3440975) (lf 3440975))) (node (node (lf 15369347237) (lf 8264961092519480180776) (lf 115456506429522) (lf 15369347237)) (node (lf 8781650092016033906830) (lf 122606955397162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316500) (lf 972885280778911752) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3449251) (lf 1044925280752042020) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 1335320) (lf 972885282792177702) (lf 90119)) (node (lf 8486322024707295297670) (lf 954858790057574446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 12818448432) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693423836756623476) (lf 972892977360420872) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1006739467) (lf 113260167282716) (lf 107758314094640) (lf 1006739467)) (node (lf 1071961176664227982) (lf 9298140911126400680014) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 122608700719172) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 118756651991052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 954848892909928580) (lf 119860592590926) (lf 882808887232200764) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 105012756086796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 14496268351) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 846758101591228436) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614215221262) (lf 9297915703657241051164) (lf 1044943972181082182) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 1004413778584485924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 972868788104249352) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 801730900873592868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 13087801408) (lf 91266713616422) (lf 1089541)) (node (lf 15637749927) (lf 1008922876307046484) (lf 15637749927) (lf 15637749927)) (node (lf 64327135043605) (lf 1004406082942500914) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 666609713886167052) (lf 16980599027) (lf 16980599027))) (node (node (lf 1206980094170578948) (lf 131952670539816) (lf 14496170032) (lf 1206980094170578948)) (node (lf 16308986035) (lf 9150593986731289870426) (lf 16308986035) (lf 16308986035)) (node (lf 1827035) (lf 122608834805830) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 6936723450620822208532) (lf 17249018097) (lf 17249018097))) (node (node (lf 1261025489527685128) (lf 123159932829786) (lf 1044938474622943292) (lf 1261025489527685128)) (node (lf 139100906021037) (lf 76973062479884) (lf 139100906021037) (lf 139100906021037)) (node (lf 15503777959) (lf 12818743388) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 909808496374530068) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 8265069172313467502620) (lf 111057922818122) (lf 2214830105)) (node (lf 1663051) (lf 90167202013220) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 945830694041813000) (lf 62129454063665) (lf 62129454063665)) (node (lf 3514795) (lf 882795694166409252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 105564660326464) (lf 882798992701292586) (lf 11074117765)) (node (lf 129205167038635) (lf 9297996778346138517550) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061571270) (lf 122608163618876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 738667311950757900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706443) (lf 102266258800686) (lf 127550597431344) (lf 13892706443)) (node (lf 30239992635415) (lf 738665112055087112) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 1044946177043005514) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 765693308298412052) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 94569274605592) (lf 891820484533469252) (lf 8043618171440365453450)) (node (lf 1581247) (lf 81370236452884) (lf 1581247) (lf 1581247)) (node (lf 136904835899561) (lf 630578720796672008) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 81371108966420) (lf 3293509) (lf 3293509))) (node (node (lf 1400995) (lf 837764099965665320) (lf 14496464976) (lf 1400995)) (node (lf 1605772) (lf 122606687223846) (lf 1605772) (lf 1605772)) (node (lf 8255332403) (lf 7305757404690416893960) (lf 8255332403) (lf 8255332403)) (node (lf 3457393) (lf 90167201890340) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 12482723864) (lf 118759201587248) (lf 13355835527)) (node (lf 846771849111306380) (lf 8855365002464456196160) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133398278219) (lf 1004413780731969604) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 846753703544717324) (lf 974943) (lf 974943))) (node (node (lf 14161240211) (lf 138550679928886) (lf 1044932977064804402) (lf 14161240211)) (node (lf 136352328237224) (lf 105012487913480) (lf 136352328237224) (lf 136352328237224)) (node (lf 8929278100447367282850) (lf 12818677840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 7453286327881157722132) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 1117005965339246616) (lf 118760409890884) (lf 88521223348365)) (node (lf 1663171) (lf 81371645861908) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 666607519426314248) (lf 16846250187) (lf 16846250187)) (node (lf 3178833) (lf 765702101975515172) (lf 3178833) (lf 3178833))) (node (node (lf 56628540153895) (lf 8855301938875533361192) (lf 127557845221480) (lf 56628540153895)) (node (lf 7584096337) (lf 105014769614890) (lf 7584096337) (lf 7584096337)) (node (lf 8121147495) (lf 882780301540491272) (lf 8121147495) (lf 8121147495)) (node (lf 3187075) (lf 882796790993518630) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087506460) (lf 891803991053746214) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 864791195556511798) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 122609640030256) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775456473) (lf 945830696323792904) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2885804043) (lf 131951865233436) (lf 108857020432432) (lf 2885804043)) (node (lf 62126769446959) (lf 9150666037728258162766) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718556701) (lf 909835989198389318) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 1044912087149379596) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 138552290541646) (lf 891816085681651772) (lf 5838921751)) (node (lf 35738222026781) (lf 882810539720867852) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 127557845188703) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 7748515297854340235284) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 7822203199355556839452) (lf 1044953874094161990) (lf 1564833)) (node (lf 5436399685) (lf 945860936114782244) (lf 5436399685) (lf 5436399685)) (node (lf 16040943823) (lf 765686706665242632) (lf 16040943823) (lf 16040943823)) (node (lf 3178845) (lf 846766895268331556) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 909820588183650346) (lf 4630585349)) (node (lf 128104447385737) (lf 1008923975818674262) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307415701) (lf 1004413779524010034) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315739) (lf 666609716033650700) (lf 16846315739) (lf 16846315739))) (node (node (lf 147336437276676) (lf 12215222326) (lf 7785283632) (lf 147336437276676)) (node (lf 1548467) (lf 9298276037806919712880) (lf 1548467) (lf 1548467)) (node (lf 12987084341976450695200) (lf 108858899685446) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952513) (lf 747678909252026388) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959660571) (lf 136354475212896) (lf 945859283089244220) (lf 3959660571)) (node (lf 106115557073053) (lf 860278798225293332) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121032807) (lf 127550597431391) (lf 8121032807) (lf 8121032807)) (node (lf 3277117) (lf 1044916484390387732) (lf 3277117) (lf 3277117))) (node (node (lf 6509830169) (lf 8043735265026314502172) (lf 1044946171204436042) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 860280998456541222) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991730552880) (lf 74774038839304) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3260771) (lf 891802892347424804) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221798021) (lf 864786790463569966) (lf 909820588586516522) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 8855301946572114755638) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798001593970114710) (lf 1044938474622804028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 118756651433996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 927837190347636870) (lf 117659421818926) (lf 8560136024794692288562) (lf 927837190347636870)) (node (lf 11437512784544503480342) (lf 105012487651336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892581) (lf 111058459811914) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 891794094777827348) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069845) (lf 1008901980485435416) (lf 972888583340376132) (lf 51129237069845)) (node (lf 1581121) (lf 1004418175557320724) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461608) (lf 6051198663690790535176) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457353) (lf 81371645968404) (lf 3457353) (lf 3457353))) (node (node (lf 1315106069458231330) (lf 963864889532268584) (lf 127550597431376) (lf 1315106069458231330)) (node (lf 100949364644900102929432590) (lf 105014501277734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 972880882732335112) (lf 16309182643) (lf 16309182643)) (node (lf 3178869) (lf 945846089486581796) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7305658333200028598407) (lf 14362001432) (lf 882808885621522480) (lf 7305658333200028598407)) (node (lf 61026184060971) (lf 9298167925027583557696) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410684874907) (lf 945863680263340100) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 891789698207891468) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074131) (lf 136351925076026) (lf 945853786067976242) (lf 46730922074131)) (node (lf 32439015923739) (lf 1004418174752014344) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 14966227024) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 801722103706828820) (lf 3440927) (lf 3440927))) (node (node (lf 720662262378037388) (lf 1008926169741606936) (lf 1044942872669552708) (lf 720662262378037388)) (node (lf 15369674949) (lf 860280998322323492) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930661) (lf 7231862342004387381256) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342673) (lf 846766893926055972) (lf 3342673) (lf 3342673))) (node (node (lf 88858040197222780681601030) (lf 8855364989270316662824) (lf 127551134302300) (lf 88858040197222780681601030)) (node (lf 63228026216531) (lf 1044940128319766570) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 8560181037701221892104) (lf 7986667575) (lf 7986667575)) (node (lf 3441021) (lf 1044926379994775590) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 1409091) (lf 91265639776294) (lf 1335429)) (node (lf 26940786647049) (lf 927847087897952320) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045651) (lf 12818546736) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018073) (lf 118756383555592) (lf 17249018073) (lf 17249018073))) (node (node (lf 10403029131) (lf 95668786282536) (lf 1044943972181000240) (lf 10403029131)) (node (lf 1369155862660497448) (lf 9150566961834990714964) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12839492372788973043740) (lf 108858027147334) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034753) (lf 7231862348601457147924) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 131955623329876) (lf 891816087560699964) (lf 14429642887)) (node (lf 1423205656265465914) (lf 76972189941772) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040927463) (lf 14967046252) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 882786898610257940) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 7822257242551085383708) (lf 108858899660870) (lf 1564827)) (node (lf 5436399625) (lf 122610043355172) (lf 5436399625) (lf 5436399625)) (node (lf 16040714415) (lf 8560054936911655288840) (lf 16040714415) (lf 16040714415)) (node (lf 3293533) (lf 846766897147379748) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 1044928579018031146) (lf 2483200005)) (node (lf 32438747488267) (lf 1135026964408533082) (lf 32438747488267) (lf 32438747488267)) (node (lf 118761551593620) (lf 1044957721042681906) (lf 118761551593620) (lf 118761551593620)) (node (lf 16846119099) (lf 8559955859918876213260) (lf 16846119099) (lf 16846119099))) (node (node (lf 11611119757) (lf 14228488276) (lf 115456506216496) (lf 11611119757)) (node (lf 12685041813) (lf 107764958093380) (lf 12685041813) (lf 12685041813)) (node (lf 123709958062240) (lf 111063492853834) (lf 123709958062240) (lf 123709958062240)) (node (lf 3219847) (lf 6936741465019331723284) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 138555109113976) (lf 118759873216572) (lf 10537361555)) (node (lf 16980091053) (lf 122605479002132) (lf 16980091053) (lf 16980091053)) (node (lf 7584161833) (lf 7785513055) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 945837291782946836) (lf 3440961) (lf 3440961))) (node (node (lf 15101075617) (lf 9298122869240100470812) (lf 118761349333072) (lf 15101075617)) (node (lf 13893197963) (lf 860290894061338662) (lf 13893197963) (lf 13893197963)) (node (lf 17181843694) (lf 801715505831755784) (lf 17181843694) (lf 17181843694)) (node (lf 3178861) (lf 909817290051633188) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4764803079) (lf 1117005968225271886) (lf 93464663031850) (lf 4764803079)) (node (lf 103915460059301) (lf 8265006138411358617658) (lf 103915460059301) (lf 103915460059301)) (node (lf 136904298930389) (lf 105015977803836) (lf 136904298930389) (lf 136904298930389)) (node (lf 140754468946108) (lf 76973598965772) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 5570207763) (lf 136351119769646) (lf 882803390747803698) (lf 5570207763)) (node (lf 1581239) (lf 882810539452432392) (lf 1581239) (lf 1581239)) (node (lf 1876131) (lf 122609640030288) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 118757188304916) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569869) (lf 981890277923356696) (lf 107758314192964) (lf 51131384569869)) (node (lf 17248559293) (lf 105013293318164) (lf 17248559293) (lf 17248559293)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 747687703466000420) (lf 3260747) (lf 3260747))) (node (node (lf 11611218085) (lf 1135001675372658728) (lf 118761349611602) (lf 11611218085)) (node (lf 1071978770998051014) (lf 105014501408806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 846751504521461768) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342709) (lf 118758262603812) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9740061028098481635332) (lf 16643981336) (lf 103360267518000) (lf 9740061028098481635332)) (node (lf 91277957943850287122169870) (lf 8855392031758801862734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1126021967331868826) (lf 107764958068804) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056431) (lf 76971988615180) (lf 2056431) (lf 2056431))) (node (node (lf 10182981046450943836164) (lf 117660629778496) (lf 1044932977064902706) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 1044940126038065160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 115461539463250) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 7305757411287486660628) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413179532) (lf 1135030259721961496) (lf 1044942873474957380) (lf 846764701413179532)) (node (lf 1630279) (lf 860285396368900132) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 972867688592605192) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277139) (lf 90165322580004) (lf 3277139) (lf 3277139))) (node (node (lf 100617059377319) (lf 9298122875837170237480) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 122607492284464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 909801897694150664) (lf 16577880279) (lf 16577880279)) (node (lf 3383707) (lf 7231970444888118886438) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 846767997195878438) (lf 155653)) (node (lf 8486322024707362447522) (lf 819750801236213806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 122608834625584) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528440393833) (lf 1044909887320621064) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11275411590) (lf 100066027552796) (lf 107757508788272) (lf 11275411590)) (node (lf 855780147877691534) (lf 8265123242996786741326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 107759387836479) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 945832895347048460) (lf 2023615) (lf 2023615))) (node (node (lf 117108525670533) (lf 138551351017536) (lf 7305793462074738245692) (lf 117108525670533)) (node (lf 138001260044443) (lf 860277698176778252) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 115461539659858) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 846758099980615700) (lf 3162407) (lf 3162407))) (node (node (lf 778267) (lf 7084306414808068325404) (lf 909835984165224518) (lf 778267)) (node (lf 127007486173319) (lf 891817740586237988) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 747672308155727880) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 90167201628196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 13087719478) (lf 118758396624934) (lf 1335435)) (node (lf 92919941079177) (lf 1135012670757371968) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045637) (lf 14966161456) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 1044909888126124040) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 116559507521576) (lf 1044946171204288560) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 9298167937122211463254) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778327) (lf 108857825738815) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 738671710534139924) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330320810210796666888) (lf 131955757547606) (lf 945859281344397372) (lf 10330320810210796666888)) (node (lf 12685107357) (lf 76972190040076) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 127550328922204) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 909808493958610964) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 8265006121918684200988) (lf 118760812445770) (lf 1564815)) (node (lf 7047094281) (lf 1044925280483532836) (lf 7047094281) (lf 7047094281)) (node (lf 70926084186161) (lf 891787497708060680) (lf 70926084186161) (lf 70926084186161)) (node (lf 3440993) (lf 972885282657959972) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 882798990822244394) (lf 11074084997)) (node (lf 102816082665643) (lf 7822239238048180518958) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415315) (lf 882808887433527356) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926889558125) (lf 7305649320498383061004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5301723143) (lf 16644407416) (lf 127550328897584) (lf 5301723143)) (node (lf 12684927125) (lf 666607518017028104) (lf 12684927125) (lf 12684927125)) (node (lf 942181) (lf 118760812568650) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 765693306687799316) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 1008892084880637976) (lf 1044938475428446268) (lf 12550627467)) (node (lf 516155) (lf 891794096455729172) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 6936606350433440595976) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 118757188796436) (lf 3178821) (lf 3178821))) (node (node (lf 417827) (lf 9150666010240467468316) (lf 14496268368) (lf 417827)) (node (lf 13557596300) (lf 1004411579695415334) (lf 13557596300) (lf 13557596300)) (node (lf 7852679251) (lf 801715507710803976) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 118758262308900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 1409048) (lf 93465736871978) (lf 11208302727)) (node (lf 103365704237220) (lf 9298140900131284402234) (lf 103365704237220) (lf 103365704237220)) (node (lf 136354476007638) (lf 1004411581708681284) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056863) (lf 972880883000770572) (lf 1056863) (lf 1056863))) (node (node (lf 12013707411) (lf 117659958689846) (lf 945853783786258482) (lf 12013707411)) (node (lf 2040001) (lf 1004411577682149384) (lf 2040001) (lf 2040001)) (node (lf 1990891) (lf 127556167467088) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 6936777493816350752788) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 981897974504865816) (lf 945863680062013508) (lf 85837127663781805736230924)) (node (lf 680003) (lf 81371108990996) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 666607517815701512) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 747687705881919524) (lf 3457359) (lf 3457359))) (node (node (lf 8412490009117514285188) (lf 9297978760649094119464) (lf 127557845188700) (lf 8412490009117514285188)) (node (lf 6510223439) (lf 882810541734133802) (lf 6510223439) (lf 6510223439)) (node (lf 13724936101522781798484) (lf 882780299929878536) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3473785) (lf 1044925281288912932) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 548888) (lf 882796792604295206) (lf 155659)) (node (lf 1384489) (lf 963865989312331822) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 6375997488) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693419988264583272) (lf 945830694713180168) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812045835) (lf 116558702215196) (lf 1044942872669356080) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 8855446074954330406990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 107764958265412) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 1044912086343974924) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 123159127523406) (lf 8560172059089269456956) (lf 1237015)) (node (lf 9224227824150619963546) (lf 122604942131212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 14497079388) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 7305793440084505690132) (lf 3195179) (lf 3195179))) (node (node (lf 1319067) (lf 1080958479038808092) (lf 108858899562566) (lf 1319067)) (node (lf 1035941177349128326) (lf 105014366961700) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 747672311108517896) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 801730901410463780) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 13825761358) (lf 1044926380263669798) (lf 872488965)) (node (lf 128104447402121) (lf 1080980470345105492) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311307530437) (lf 882810542271004722) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980599019) (lf 6567707499954620760076) (lf 16980599019) (lf 16980599019))) (node (node (lf 147335430619140) (lf 136350717116456) (lf 6174670896) (lf 147335430619140)) (node (lf 16308920467) (lf 9298167939321234718810) (lf 16308920467) (lf 16308920467)) (node (lf 1827031) (lf 1044943978019749958) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 7231871355800711905300) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261025489527668744) (lf 136354072559706) (lf 103361341423676) (lf 1261025489527668744)) (node (lf 12953559213) (lf 76973599350796) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266164902) (lf 7785406556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 945837291111841812) (lf 3440955) (lf 3440955))) (node (node (lf 4362346525) (lf 8855364982673246896156) (lf 111058459689034) (lf 4362346525)) (node (lf 50033081278475) (lf 105014367256612) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926083956785) (lf 118756382998536) (lf 70926083956785) (lf 70926083956785)) (node (lf 3539297) (lf 882795694703280164) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 107215270019136) (lf 882798993238163498) (lf 13221601413)) (node (lf 102816082649227) (lf 7822284274044454305838) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191327264458147414166) (lf 1004418178241675324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 846753699786522636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222791) (lf 105564793733166) (lf 127551134302256) (lf 11745222791)) (node (lf 65424633258023) (lf 860278797419986952) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 1044946171204460618) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 801722100888240148) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1134999473395925016) (lf 8560181070686570725444) (lf 1286173)) (node (lf 1564859) (lf 122605479264276) (lf 1564859) (lf 1564859)) (node (lf 136905372803241) (lf 8559919828922833928200) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 81371645837332) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 864785697729937448) (lf 127550328897616) (lf 1466531)) (node (lf 1695823) (lf 945860936248999974) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 7453331357280361742344) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 90167738761252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 12885426200) (lf 1044932977064558640) (lf 11208417415)) (node (lf 103365704188044) (lf 9298086860234290741312) (lf 103365704188044) (lf 103365704188044)) (node (lf 104576584825608357357961242) (lf 107764957970500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 882782498147827724) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161436819) (lf 105565599039546) (lf 97863783284786) (lf 14161436819)) (node (lf 1531963) (lf 74773166686216) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 7248535632) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 801722102901522452) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 1135020364117164056) (lf 1044953873959944260) (lf 103914654638221)) (node (lf 1728707) (lf 122605479559188) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 6125057697579801018376) (lf 16846250155) (lf 16846250155)) (node (lf 3211601) (lf 765702103854563364) (lf 3211601) (lf 3211601))) (node (node (lf 30239724199943) (lf 9150449844055423057960) (lf 127557845287016) (lf 30239724199943)) (node (lf 1513271053890756686) (lf 118760074985514) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147479) (lf 891787498379329544) (lf 8121147479) (lf 8121147479)) (node (lf 3219847) (lf 91264834207782) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 11275624488) (lf 972886382303821862) (lf 1106053)) (node (lf 26940786663433) (lf 1080963977670688822) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056095482002) (lf 14497079344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 118756383358984) (lf 16712130793) (lf 16712130793))) (node (node (lf 5033287691) (lf 136349911810076) (lf 945864778902454320) (lf 5033287691)) (node (lf 62126769446953) (lf 9298239990318203011150) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861204) (lf 909835982755938374) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067521) (lf 76973599457292) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 117661971955796) (lf 972886383780216892) (lf 12282159251)) (node (lf 68723839311931) (lf 882782499154460684) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927719) (lf 127558315868264) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 972885281584218132) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 9297942725255005323292) (lf 118760544239686) (lf 1826977)) (node (lf 7047012421) (lf 945846088077295652) (lf 7047012421) (lf 7047012421)) (node (lf 16040943791) (lf 7231889363602151653384) (lf 16040943791) (lf 16040943791)) (node (lf 3195229) (lf 972880884611383332) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1409392645) (lf 14362632278) (lf 93463857463338) (lf 1409392645)) (node (lf 15637749897) (lf 1080981569856733270) (lf 15637749897) (lf 15637749897)) (node (lf 118761551708356) (lf 118760075051058) (lf 118761551708356) (lf 118761551708356)) (node (lf 16846315707) (lf 7748299120674179547148) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246859) (lf 12483657786) (lf 115454895603760) (lf 10537246859)) (node (lf 1466533) (lf 105014367084580) (lf 1466533) (lf 1466533)) (node (lf 106390194929471084095471648) (lf 122608834936902) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248821441) (lf 747678909788897300) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 138553498501216) (lf 118759873019964) (lf 6107144219)) (node (lf 139101174472877) (lf 1004393986301149204) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047274537) (lf 127558314983528) (lf 7047274537) (lf 7047274537)) (node (lf 3350935) (lf 81371108868116) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 8265096193911231774748) (lf 111057922916426) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 105014500917286) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541480) (lf 74774575710216) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309923) (lf 8560181053094384680996) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7231862348606289805445) (lf 1080969471201927232) (lf 909820589391822890) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 8855401025763917086774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709622509781) (lf 1044940129527726140) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672121417788) (lf 76971988353036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1204243) (lf 119858445107246) (lf 882803388868755506) (lf 1204243)) (node (lf 12282388647) (lf 860285394489851912) (lf 12282388647) (lf 12282388647)) (node (lf 1925349) (lf 122609103437898) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 909808493555744788) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 981884780365135896) (lf 909834884116725828) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 118760074805268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117020816129425576) (lf 666607514862911496) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3539273) (lf 747687701318516772) (lf 3539273) (lf 3539273))) (node (node (lf 10773348921001831055364) (lf 1008900885806055464) (lf 127551134302288) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 122606687322150) (lf 131405532717255) (lf 131405532717255)) (node (lf 1126035163082014898) (lf 846751502910849032) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3228021) (lf 118758262407204) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1122313) (lf 14630469656) (lf 891816085010481200) (lf 1122313)) (node (lf 26941189316623) (lf 9150666030031676768320) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003407855771) (lf 1004418178778546244) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 891789699281633292) (lf 2105567) (lf 2105567))) (node (node (lf 46731190542357) (lf 138550948364346) (lf 1044953872751984690) (lf 46731190542357)) (node (lf 67623924949035) (lf 118756383383560) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 118761350226002) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 8560090972305744085012) (lf 3490079) (lf 3490079))) (node (node (lf 846764701413228692) (lf 1117012562409111576) (lf 107759388033092) (lf 846764701413228692)) (node (lf 14295801989) (lf 1004396186398179364) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 7305649318299359805448) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162451) (lf 882795691481890852) (lf 3162451) (lf 3162451))) (node (node (lf 88859811120685952419553314) (lf 8265096200508301541416) (lf 7785513052) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 122606955888682) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 891787500258377736) (lf 16712130803) (lf 16712130803)) (node (lf 3506557) (lf 91267250126886) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 1597612) (lf 1044926379995037734) (lf 1138823)) (node (lf 57727649128485) (lf 963875884916981824) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995624981) (lf 6376095792) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712016089) (lf 1044909887320719368) (lf 16712016089) (lf 16712016089))) (node (node (lf 11476770955) (lf 100066832859176) (lf 108858899480624) (lf 11476770955)) (node (lf 1369155863667154984) (lf 9298140914424935563348) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12839492374438441811996) (lf 945864779774967878) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8657969249) (lf 738671708118220820) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 136353669906516) (lf 909830484191166524) (lf 14429905047)) (node (lf 1423205656064114716) (lf 122604942393356) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577798375) (lf 14497079412) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 891794095449096212) (lf 3195187) (lf 3195187))) (node (node (lf 1826971) (lf 8264979100320919928860) (lf 108859436531782) (lf 1826971)) (node (lf 7047012361) (lf 105014367060004) (lf 7047012361) (lf 7047012361)) (node (lf 8855513644349823500462) (lf 765686710691774472) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342685) (lf 846766897684250660) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 846770193803214890) (lf 4630683653)) (node (lf 58827831894059) (lf 1080987067414872160) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 122607492759602) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 666609717912698892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 774704907278172292) (lf 14362706006) (lf 14496268336) (lf 774704907278172292)) (node (lf 12013838485) (lf 122608834625599) (lf 12013838485) (lf 12013838485)) (node (lf 140752589668512) (lf 111057050402890) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260675) (lf 7231889370199221420052) (lf 3260675) (lf 3260675))) (node (node (lf 12550643867) (lf 783712100156669976) (lf 1044938474623041596) (lf 12550643867)) (node (lf 16980091037) (lf 1004406080929234964) (lf 16980091037) (lf 16980091037)) (node (lf 8121032745) (lf 14966227052) (lf 8121032745) (lf 8121032745)) (node (lf 3473729) (lf 945837292856688660) (lf 3473729) (lf 3473729))) (node (node (lf 123158188531868) (lf 8265123215508996046876) (lf 115454895603792) (lf 123158188531868)) (node (lf 15772377291) (lf 1004406082137194534) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541480) (lf 7748434226463977652232) (lf 140753663541480) (lf 140753663541480)) (node (lf 3244397) (lf 972888581192892452) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617368583) (lf 1008922875703066708) (lf 1044928579018293290) (lf 2617368583)) (node (lf 95119232770189) (lf 8855301948771138011194) (lf 95119232770189) (lf 95119232770189)) (node (lf 1117015867454570708) (lf 103361341546556) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140754468946108) (lf 801717704855011340) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3422773267) (lf 138550143057966) (lf 882803391284674610) (lf 3422773267)) (node (lf 1499305) (lf 882780300131205128) (lf 1499305) (lf 1499305)) (node (lf 1925351) (lf 14496292944) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 81370034864148) (lf 3326229) (lf 3326229))) (node (node (lf 85835946946058649289785356) (lf 1008911876090232856) (lf 1044942872669454404) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 81370236551188) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449976939) (lf 7305577260705321746440) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 972868789983297572) (lf 3293515) (lf 3293515))) (node (node (lf 125905692598437) (lf 6862972514117985091624) (lf 115455969427538) (lf 125905692598437)) (node (lf 999912930287337614) (lf 105014501474342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582389332) (lf 7305793433487435923464) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3252619) (lf 1044925280483508260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92368171745412) (lf 16912449560) (lf 1044938474622779440) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 9150539936938691559502) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1126021967331803290) (lf 107758515617860) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056415) (lf 1044912086343876620) (lf 2056415) (lf 2056415))) (node (node (lf 10537312403) (lf 119859653066816) (lf 97864320254002) (lf 10537312403)) (node (lf 103916399648939) (lf 1044909887320743944) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 115455097012306) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 7453331363877431509012) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 1135039055815114776) (lf 107759925035076) (lf 270363)) (node (lf 5839118407) (lf 860290893927120932) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441399517284) (lf 738665111853760520) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293523) (lf 945846087204601892) (lf 3293523) (lf 3293523))) (node (node (lf 96218610196615) (lf 8855446054063609479208) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222074355730) (lf 105015977410608) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 909801899304763400) (lf 16577781975) (lf 16577781975)) (node (lf 3408255) (lf 7453331373773036159014) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 1335363) (lf 882796791798988838) (lf 286725)) (node (lf 8486285992611741450374) (lf 837765199745728558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133604958691475) (lf 111063492804656) (lf 133604958691475) (lf 133604958691475)) (node (lf 70926621122665) (lf 74774039101448) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11275411588) (lf 102265050841116) (lf 945863679390810160) (lf 11275411588)) (node (lf 1071961176664260774) (lf 8855419053356566134862) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 107764958199876) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 118756651794444) (lf 1958111) (lf 1958111))) (node (node (lf 14295474325) (lf 116562057658446) (lf 882808886426894396) (lf 14295474325)) (node (lf 7010609527555859234970) (lf 860278797688422412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15369543845) (lf 115456506323026) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 8560136008302017871892) (lf 3211559) (lf 3211559))) (node (node (lf 188431) (lf 7822176177757792567324) (lf 118760544010310) (lf 188431)) (node (lf 127008023044231) (lf 891802892548751396) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 7231871349203642138632) (lf 7584210991) (lf 7584210991)) (node (lf 3539287) (lf 90167738499108) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 12483584058) (lf 1044953871946678310) (lf 1597579)) (node (lf 128104447402149) (lf 1008919577772163150) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995510293) (lf 12818743344) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 74774576201736) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 117659019165736) (lf 111058459639856) (lf 13624500363)) (node (lf 12550856883) (lf 9298239994716249522262) (lf 12550856883) (lf 12550856883)) (node (lf 778319) (lf 108864469696582) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 747678905225494548) (lf 17249050849) (lf 17249050849))) (node (node (lf 1261025489527685140) (lf 136353804124246) (lf 118759872921660) (lf 1261025489527685140)) (node (lf 16980091067) (lf 1044912086343999500) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 127558314950748) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 909808494763917332) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627507527822) (lf 8855301932278463594524) (lf 111056849076298) (lf 8191210140627507527822)) (node (lf 1477237857751449668) (lf 1044957720103157796) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 62129722499121) (lf 909801896485978120) (lf 62129722499121) (lf 62129722499121)) (node (lf 3473761) (lf 882795693092667428) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 882798991627550762) (lf 13221568645)) (node (lf 96218878664843) (lf 7822257252446690033710) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441748119) (lf 1004411581171810364) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889492541) (lf 738667310071709708) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5301985295) (lf 16912842876) (lf 7248511024) (lf 5301985295)) (node (lf 103366039732372) (lf 1004384089891045384) (lf 103366039732372) (lf 103366039732372)) (node (lf 827459) (lf 122610043666506) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 8560054943508725055508) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 1080949679992307736) (lf 891820483728162884) (lf 14698111115)) (node (lf 516151) (lf 1004411578487455764) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 630578719991365640) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 118757188861972) (lf 3227973) (lf 3227973))) (node (node (lf 1351843) (lf 9298239962830412316700) (lf 127557845188688) (lf 1351843)) (node (lf 13557596300) (lf 909832139229970470) (lf 13557596300) (lf 13557596300)) (node (lf 7852679219) (lf 801715508247674888) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 90166128148516) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355786375) (lf 11677319192) (lf 1044928579286925354) (lf 13355786375)) (node (lf 95119165653132) (lf 9298167921729048674362) (lf 95119165653132) (lf 95119165653132)) (node (lf 136354476007636) (lf 909834889686761540) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007735) (lf 8560136003903971360780) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 131953610063926) (lf 118759201833010) (lf 14161191059)) (node (lf 2039977) (lf 909832137216704520) (lf 2039977) (lf 2039977)) (node (lf 1925283) (lf 127550328922192) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 7231925398996240449556) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 1008919572671741976) (lf 945863681135755332) (lf 86322065875085)) (node (lf 1614019) (lf 122605479493652) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 6936741473815424745508) (lf 3490127) (lf 3490127))) (node (node (lf 1368103) (lf 7084387486198430908456) (lf 14496399452) (lf 1368103)) (node (lf 7583965263) (lf 891817740988891178) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250566740) (lf 8560172030501967134728) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3506553) (lf 90167738990628) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 1597464) (lf 882796793678037030) (lf 548875)) (node (lf 26940786663461) (lf 1080959579624177710) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043744303020015894674) (lf 14965932080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623464) (lf 8560235080896750436360) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 2885787659) (lf 119857237147676) (lf 107759387836464) (lf 2885787659)) (node (lf 35737416622121) (lf 9150593980134220103758) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555767837) (lf 107759924928580) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067577) (lf 76973062455308) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691192343) (lf 131955220676686) (lf 882808888305942588) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 860285394758287372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 14496292956) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 7453367392674450538516) (lf 3309867) (lf 3309867))) (node (node (lf 1319063) (lf 6862972507520915324956) (lf 108859436433478) (lf 1319063)) (node (lf 1035945575395639430) (lf 90166329475108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 8560036922513145774088) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 7231970443788607258660) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 13826023502) (lf 91267250618406) (lf 1409359877)) (node (lf 11342749833) (lf 1117009267364134996) (lf 11342749833) (lf 11342749833)) (node (lf 119311307530389) (lf 1004410480989077554) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980599003) (lf 6936642381429482881036) (lf 16980599003) (lf 16980599003))) (node (node (lf 147336437276682) (lf 138549740404776) (lf 127550328799280) (lf 147336437276682)) (node (lf 133603213631667) (lf 9298239996915272777818) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 1044943972181205062) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 747678907372978196) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 138553095848026) (lf 103361878294588) (lf 1269787)) (node (lf 12953559197) (lf 860277698713649172) (lf 12953559197) (lf 12953559197)) (node (lf 1908841) (lf 14966227036) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 118757188567060) (lf 3506491) (lf 3506491))) (node (node (lf 6509830173) (lf 9150512887853136592924) (lf 118760812544074) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 90167738884132) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991999184976) (lf 74772965097480) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162467) (lf 891802891542118436) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 138550008840227) (lf 972886382572257322) (lf 11074183301)) (node (lf 129205167055019) (lf 9298113871936450363438) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571222) (lf 118760075132988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 891789696731316236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 113261375242286) (lf 7785513008) (lf 13892706439)) (node (lf 65424633159703) (lf 1004393985495842824) (lf 65424633159703) (lf 65424633159703)) (node (lf 876611) (lf 1044957722653294666) (lf 876611) (lf 876611)) (node (lf 3260685) (lf 846758097833033748) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 105564659515416) (lf 891820485607211076) (lf 15944730714125)) (node (lf 1564855) (lf 945860935041040404) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 630578721870413832) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162439) (lf 1044916484659019796) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 927836092513239080) (lf 7248511056) (lf 1351717)) (node (lf 44535523139655) (lf 1004418176765280294) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 846751502105542664) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 945846087875969060) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355901063) (lf 13825064984) (lf 97863783039024) (lf 13355901063)) (node (lf 1433647) (lf 9298113881832055013440) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 107758515519556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 882782500026875916) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 113262180548666) (lf 97864320155698) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 122604673957896) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 14966161488) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 7748434233061047418900) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 981901273039798296) (lf 118760410021956) (lf 103914386137229)) (node (lf 1613893) (lf 860278799299035172) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 738665108900970504) (lf 15772246187) (lf 15772246187)) (node (lf 3260753) (lf 765702104391434276) (lf 3260753) (lf 3260753))) (node (node (lf 56628540203047) (lf 9298023796645367906344) (lf 14496465004) (lf 56628540203047)) (node (lf 1728595) (lf 122610043404330) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 972886380290555912) (lf 8121147447) (lf 8121147447)) (node (lf 3391869) (lf 118758396264486) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 1409059) (lf 891803993469665318) (lf 1138821)) (node (lf 57727649128487) (lf 864793394579767354) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 14496292912) (lf 1744981) (lf 1744981)) (node (lf 141303956185305) (lf 1044953869933412360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5033517067) (lf 138548935098396) (lf 118760543928368) (lf 5033517067)) (node (lf 1369129474381430824) (lf 9298276019115222040654) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12839366271999406669852) (lf 1004413780866187334) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034801) (lf 738671705970737172) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 119860995244116) (lf 891816086486958140) (lf 14429642899)) (node (lf 68723570860061) (lf 891789698409218060) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 14497079404) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 882786896999645204) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 8855256896282189807644) (lf 118760544305222) (lf 1269911)) (node (lf 4765294601) (lf 118760074936356) (lf 4765294601) (lf 4765294601)) (node (lf 16040911055) (lf 765686708812726280) (lf 16040911055) (lf 16040911055)) (node (lf 3244381) (lf 846766896073637924) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 118758664699946) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1008926174841929818) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118761551708308) (lf 118759201955890) (lf 118761551708308) (lf 118761551708308)) (node (lf 16846250203) (lf 972858892767887372) (lf 16846250203) (lf 16846250203))) (node (node (lf 11610988683) (lf 12886310976) (lf 1044950569250865200) (lf 11610988683)) (node (lf 1466517) (lf 122606687084582) (lf 1466517) (lf 1466517)) (node (lf 12987084341976450596896) (lf 108859436556358) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 765693303735009300) (lf 3162371) (lf 3162371))) (node (node (lf 6107127819) (lf 136355548954736) (lf 1044953873423073340) (lf 6107127819)) (node (lf 139101174472861) (lf 1004396185324437524) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121098345) (lf 127551134302303) (lf 8121098345) (lf 8121098345)) (node (lf 3375425) (lf 81371645739028) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 8855392004271011168284) (lf 111058459787338) (lf 12953329821)) (node (lf 14698537163) (lf 860285396503117862) (lf 14698537163) (lf 14698537163)) (node (lf 140753663541480) (lf 6936777487219280986120) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342691) (lf 891802893421166628) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1105927) (lf 1008919577168183374) (lf 909820591002435626) (lf 1105927)) (node (lf 8633913990596238000266) (lf 9298239977124063477814) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043093) (lf 1044938474623066172) (lf 136903762043093) (lf 136903762043093)) (node (lf 17181942010) (lf 1044912086343614476) (lf 17181942010) (lf 17181942010))) (node (node (lf 1812111379) (lf 123156980039726) (lf 882803389674061874) (lf 1812111379)) (node (lf 12282290327) (lf 801715506838388744) (lf 12282290327) (lf 12282290327)) (node (lf 1990885) (lf 115461539381328) (lf 1990885) (lf 1990885)) (node (lf 3227925) (lf 81369229557780) (lf 3227925) (lf 3227925))) (node (node (lf 51129237020685) (lf 864793387331960856) (lf 945863679390908484) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 118757188689940) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621465768) (lf 6567707497755597504520) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162443) (lf 6936723459416915230756) (lf 3162443) (lf 3162443))) (node (node (lf 10773348921001831055364) (lf 1080958479844114472) (lf 7785513040) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 1044940128051331110) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 8560136001704948105224) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277173) (lf 1044953871812460580) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1677795333) (lf 15033171992) (lf 103359462211632) (lf 1677795333)) (node (lf 61026184060967) (lf 9298239982621621616704) (lf 61026184060967) (lf 61026184060967)) (node (lf 1126021967331868874) (lf 118760409915460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105535) (lf 945832893065330700) (lf 2105535) (lf 2105535))) (node (node (lf 10182728842672787832836) (lf 113262583201856) (lf 118759202062386) (lf 10182728842672787832836)) (node (lf 67623924949019) (lf 122610043125768) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852630117) (lf 118761349439570) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 801722105317441556) (lf 3522847) (lf 3522847))) (node (node (lf 846764701413228684) (lf 1135026961187029016) (lf 107759924904004) (lf 846764701413228684)) (node (lf 15369543813) (lf 105014366699556) (lf 15369543813) (lf 15369543813)) (node (lf 13429788193594314408036) (lf 738665111048454152) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195219) (lf 891802890870849572) (lf 3195219) (lf 3195219))) (node (node (lf 88859811084653856798556166) (lf 9298113868637915480104) (lf 127551134335080) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 122606955954218) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 891787500795248648) (lf 16712130791) (lf 16712130791)) (node (lf 3539325) (lf 801732000385220646) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 11678277678) (lf 91266713518118) (lf 1204359)) (node (lf 57727112224777) (lf 981890283426496576) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 127556167467056) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315186392) (lf 74774039199752) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 13624254603) (lf 102265856147496) (lf 108859436351536) (lf 13624254603)) (node (lf 1466419) (lf 9298167936022699835476) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1004418178912763974) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 7748371182666264117268) (lf 8657969217) (lf 8657969217))) (node (node (lf 963870385950048390) (lf 138552693194836) (lf 972888582803505212) (lf 963870385950048390)) (node (lf 12953559227) (lf 945832893937762316) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 14496464991) (lf 15638257863) (lf 15638257863)) (node (lf 3326259) (lf 972886381095862292) (lf 3326259) (lf 3326259))) (node (node (lf 1237135) (lf 8855274910680699322396) (lf 1044943972449714246) (lf 1237135)) (node (lf 7047094341) (lf 90166329573412) (lf 7047094341) (lf 7047094341)) (node (lf 1974385) (lf 801715503818473480) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 972880885014036522) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 1135030262943416416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12618104422856248672278) (lf 97864320278578) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 666609718449569804) (lf 2072701) (lf 2072701))) (node (node (lf 1171471) (lf 14631141466) (lf 127557845188656) (lf 1171471)) (node (lf 1548453) (lf 14497079391) (lf 1548453) (lf 1548453)) (node (lf 1153045214564909216) (lf 945866978798223434) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3285391) (lf 7453250299084138692628) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 837755296490422296) (lf 103361341521980) (lf 14698127515)) (node (lf 9298023808194401632412) (lf 882810540257738772) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108807751488355205487820840) (lf 5460866824533992112136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 945837293393559572) (lf 3506497) (lf 3506497))) (node (node (lf 303139) (lf 8855419025868775440412) (lf 1044950569250865232) (lf 303139)) (node (lf 8634058124478159274122) (lf 882810541465698342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181843688) (lf 972875385174114312) (lf 17181843688) (lf 17181843688)) (node (lf 3260781) (lf 909817290856939556) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4765048839) (lf 1008922877850550356) (lf 93465736773674) (lf 4765048839)) (node (lf 103915460059277) (lf 9298023806540972556346) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159866687700) (lf 122608163848252) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980590780) (lf 801717707270930444) (lf 16980590780) (lf 16980590780))) (node (node (lf 5570453523) (lf 102266795671606) (lf 891810590539431986) (lf 5570453523)) (node (lf 2039991) (lf 1004410478170505224) (lf 2039991) (lf 2039991)) (node (lf 1990887) (lf 14967046224) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 1044916484390125588) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 1080969471201902616) (lf 107759387934788) (lf 85837127663781805736280084)) (node (lf 565315) (lf 122605479362580) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 666607517010395144) (lf 8255283307) (lf 8255283307)) (node (lf 3342667) (lf 747687704271306788) (lf 3342667) (lf 3342667))) (node (node (lf 11342749829) (lf 7084333443002902364200) (lf 115456506298450) (lf 11342749829)) (node (lf 1071978770998050958) (lf 122606687518758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 882780299124572168) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375481) (lf 90167201988644) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9195012228) (lf 92369446043676) (lf 103361341259824) (lf 9195012228)) (node (lf 96218744414351) (lf 8043744299713359953998) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 1044942878508122180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 76973062357004) (lf 2056383) (lf 2056383))) (node (node (lf 117108525670547) (lf 123158187999296) (lf 1044932977333436466) (lf 117108525670547)) (node (lf 103916399583387) (lf 74774039224328) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 846758099175309332) (lf 3260709) (lf 3260709))) (node (node (lf 270359) (lf 774711505353768988) (lf 972888583474593862) (lf 270359)) (node (lf 98531217821735768159698950) (lf 882810541331480612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868452) (lf 8560027915313891016712) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342675) (lf 118758262046756) (lf 3342675) (lf 3342675))) (node (node (lf 127005338443943) (lf 9298167911833444024360) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 107764957872176) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 945830694042075144) (lf 16577781943) (lf 16577781943)) (node (lf 3441023) (lf 846767994779959334) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 286744) (lf 7748515307749944885286) (lf 548869)) (node (lf 8486322021408760414342) (lf 864786797510000686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361377491) (lf 111057050353712) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515496) (lf 74774575972360) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1138699) (lf 105563585773596) (lf 118760409694256) (lf 1138699)) (node (lf 1071961176664260750) (lf 9150566958536455831630) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 107759388057668) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 118756651925516) (lf 1958079) (lf 1958079))) (node (node (lf 14295408773) (lf 117661569302606) (lf 972885284268572732) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 1004393985764278284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 127558718357668) (lf 122609640308818) (lf 127558718357668) (lf 127558718357668)) (node (lf 3227943) (lf 846758101054357524) (lf 3227943) (lf 3227943))) (node (node (lf 778263) (lf 8264898035527627112476) (lf 108857825820742) (lf 778263)) (node (lf 1035945575865442498) (lf 1004411579561197604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 747672310303211528) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 801730898994544676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 118758396821542) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 981901278542774356) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045589) (lf 7785406512) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 6051198665889813790732) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155085) (lf 123156577386536) (lf 115454224498736) (lf 1155085)) (node (lf 12550824083) (lf 8855446081551400173658) (lf 12550824083) (lf 12550824083)) (node (lf 1843423) (lf 108858027245638) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 6567788569145960087572) (lf 17249050817) (lf 17249050817))) (node (node (lf 1261021641035644936) (lf 138552827412566) (lf 103360267681852) (lf 1261021641035644936)) (node (lf 103916399599773) (lf 1044957718492545036) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781927) (lf 7248535644) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 909808495837659156) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 9298023790048298139676) (lf 1044946171204337738) (lf 1318945)) (node (lf 1477237857751433224) (lf 105014367191076) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 70926084153393) (lf 74772159791112) (lf 70926084153393) (lf 70926084153393)) (node (lf 3490145) (lf 8560172045895129923620) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 113260637044760) (lf 8560172049193664806954) (lf 10000375941)) (node (lf 129204361732267) (lf 8855274920576303972398) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804116164807) (lf 1004413780195098684) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 972867688861040652) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 100067235512366) (lf 7785381936) (lf 11745222795)) (node (lf 1499191) (lf 860277697908342792) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 111057050501194) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 765693307761541140) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 1134992876326060056) (lf 972886384317087812) (lf 14698373275)) (node (lf 516143) (lf 105013293219860) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 972854494452875272) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260741) (lf 1044916484390486036) (lf 3260741) (lf 3260741))) (node (node (lf 1368227) (lf 819749701456150568) (lf 14496399440) (lf 1368227)) (node (lf 1654924) (lf 1004413778718703654) (lf 1654924) (lf 1654924)) (node (lf 7986896947) (lf 7231970428395444469768) (lf 7986896947) (lf 7986896947)) (node (lf 3441009) (lf 1044925280483409956) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208351879) (lf 12214255640) (lf 97861903990832) (lf 11208351879)) (node (lf 103365704237196) (lf 9298239979323086733370) (lf 103365704237196) (lf 103365704237196)) (node (lf 1794139) (lf 909834883244310596) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 846753703007846412) (lf 974959) (lf 974959))) (node (node (lf 14161207443) (lf 136351656640566) (lf 97862709542962) (lf 14161207443)) (node (lf 16711688361) (lf 909801897895477256) (lf 16711688361) (lf 16711688361)) (node (lf 1990819) (lf 127558314950736) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7305712375291212873748) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 1080977167783411736) (lf 945863681672626244) (lf 103914386186381)) (node (lf 1630403) (lf 105013293514772) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 666607518889443336) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 7231889378995314442276) (lf 3539279) (lf 3539279))) (node (node (lf 30239724216359) (lf 9297996775047603634216) (lf 14496464988) (lf 30239724216359)) (node (lf 62128917192783) (lf 1004411579963850794) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 882780301003620360) (lf 2023543) (lf 2023543)) (node (lf 3539321) (lf 6936741474914936373286) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 10940022812) (lf 882796794214907942) (lf 286739)) (node (lf 22542605918217) (lf 1135002775152721966) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 115461539381296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693423836756607080) (lf 945830695786921992) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5033271307) (lf 123155772080156) (lf 107759924707376) (lf 5033271307)) (node (lf 62125695688745) (lf 9298167932724164952142) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 122608700784708) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 1044912086612508684) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838675991) (lf 136353267253326) (lf 882808888842813500) (lf 5838675991)) (node (lf 1548349) (lf 860290892316508172) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 14967046236) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 882786896194338836) (lf 3326251) (lf 3326251))) (node (node (lf 1319055) (lf 7084333436405832597532) (lf 118760544108614) (lf 1319055)) (node (lf 8486466157489704943750) (lf 122606553006116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 747672312182259720) (lf 16175194287) (lf 16175194287)) (node (lf 3539291) (lf 7453331372673524531236) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 14228414548) (lf 882798990016774186) (lf 2483101701)) (node (lf 15637749925) (lf 1135023665873649748) (lf 15637749925) (lf 15637749925)) (node (lf 117112149942421) (lf 1004411580500721714) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 7231790286609372577804) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206980094170578948) (lf 11678351406) (lf 7248412720) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 9298240000213807661152) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 108864469827654) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 7748380189865518874644) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946378259) (lf 131956428636256) (lf 945859282015502396) (lf 1946378259)) (node (lf 16980123837) (lf 1004392886789505044) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642343) (lf 127556167499880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 81370035126292) (lf 3522875) (lf 3522875))) (node (node (lf 4362346521) (lf 9298086840443081441308) (lf 118760812740682) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 122606553301028) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991998988336) (lf 1044909887320358920) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3228003) (lf 972886382169604132) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221666949) (lf 138550008840259) (lf 891806191956049962) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 7084387493895012302902) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061472918) (lf 122610043551804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 76971183046668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892968591) (lf 116559910174766) (lf 846774591849726002) (lf 13892968591)) (node (lf 11437512784544503578646) (lf 860280996443275272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 106994141370981130044981282) (lf 111057922941002) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 882786895388868628) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 131952938975256) (lf 891820486144081988) (lf 33537051025429)) (node (lf 1564847) (lf 945837291984273428) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063144) (lf 630578722407284744) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375433) (lf 1044916485195890708) (lf 3375433) (lf 3375433))) (node (node (lf 1315073083908046852) (lf 954857690277511208) (lf 7785381968) (lf 1315073083908046852)) (node (lf 100949364644900102929465358) (lf 122610043371558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 7748479262460251439112) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 945846088949710884) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13356032135) (lf 14227767320) (lf 97864319909936) (lf 13356032135)) (node (lf 26941189349415) (lf 8855401031261475225664) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855819) (lf 945863686705791044) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 891789697402585100) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 131953878499386) (lf 8560235103986494619698) (lf 1220629)) (node (lf 67624059232307) (lf 945830694914506760) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852597349) (lf 7785406544) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 972875385979420692) (lf 3359007) (lf 3359007))) (node (node (lf 6936696433977169445004) (lf 1135023662652096536) (lf 118760410087492) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 1004393987374891044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 6936714436824497684488) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293521) (lf 801730896981262372) (lf 3293521) (lf 3293521))) (node (node (lf 56628540137479) (lf 8265069178910537269288) (lf 127550597431388) (lf 56628540137479)) (node (lf 50033618231379) (lf 122606955757610) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 891787499184635912) (lf 7986798647) (lf 7986798647)) (node (lf 3416479) (lf 91265639514150) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 1409187) (lf 118758396526630) (lf 1204357)) (node (lf 57727112241161) (lf 1080966176693944378) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 14967046192) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018089) (lf 118756383490056) (lf 17249018089) (lf 17249018089))) (node (node (lf 9597722763) (lf 11544100904) (lf 108857825738800) (lf 9597722763)) (node (lf 11216124835161333678120) (lf 8265123246295321624660) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12839492374438441861148) (lf 108864469598278) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034785) (lf 6936714443421567451156) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 123159530176596) (lf 8560181066288524214332) (lf 12282159239)) (node (lf 68723839311901) (lf 1004411577950584844) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 14496399455) (lf 6912794663) (lf 6912794663)) (node (lf 3326257) (lf 8560172037099036901396) (lf 3326257) (lf 3326257))) (node (node (lf 1269903) (lf 9297978754052024352796) (lf 1044943972181180486) (lf 1269903)) (node (lf 7047094343) (lf 118758262431780) (lf 7047094343) (lf 7047094343)) (node (lf 16040911023) (lf 972870987127537672) (lf 16040911023) (lf 16040911023)) (node (lf 3277149) (lf 8560136017098110894116) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630618117) (lf 14631067738) (lf 93464662769706) (lf 4630618117)) (node (lf 1400875) (lf 1080983768879988826) (lf 1400875) (lf 1400875)) (node (lf 117112082825364) (lf 122610043469874) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846250171) (lf 666609716838957068) (lf 16846250171) (lf 16846250171))) (node (node (lf 11610988677) (lf 13825835086) (lf 115455969345584) (lf 11610988677)) (node (lf 12685041829) (lf 12818571312) (lf 12685041829) (lf 12685041829)) (node (lf 140752589668568) (lf 122608835002438) (lf 140752589668568) (lf 140752589668568)) (node (lf 3187075) (lf 6567806583544469602324) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 138554572243056) (lf 118759873151036) (lf 6107389979)) (node (lf 12684992669) (lf 105013292957716) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642281) (lf 127558315049064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 972892978165727252) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 9298113862040845713436) (lf 1044946171472969802) (lf 15100813469)) (node (lf 15772278987) (lf 1004400584578973734) (lf 15772278987) (lf 15772278987)) (node (lf 16175186152) (lf 7231925392399170682888) (lf 16175186152) (lf 16175186152)) (node (lf 3211625) (lf 891802893958037540) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 1008919579315667022) (lf 118758664962090) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 7822284280641524072506) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136904298930391) (lf 1044957721713770556) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754468946108) (lf 76973062094860) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3422724115) (lf 131953073193006) (lf 8560172053591711318066) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 860290892048072712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 115455096930384) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 945837291111579668) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569877) (lf 1135009369000722456) (lf 118760409792580) (lf 51131384569877)) (node (lf 11806492703664705503264) (lf 122610043224084) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1117024664621449384) (lf 6936642379230459625480) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244363) (lf 7231871364596804927524) (lf 3244363) (lf 3244363))) (node (node (lf 1315106069256880132) (lf 1116987276863143976) (lf 118761349414994) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 1044957720237375526) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867109) (lf 846751503984590856) (lf 68727597867109) (lf 68727597867109)) (node (lf 3309941) (lf 118758262538276) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2751668233) (lf 16107044888) (lf 118759872757808) (lf 2751668233)) (node (lf 91277957943850287122169894) (lf 8265096221399022469198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999919527894007962) (lf 122610043617348) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056439) (lf 118756651696140) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 116561118134336) (lf 118759202127922) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 74773166784520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 122610043732050) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 7231970434992514236436) (lf 3178789) (lf 3178789))) (node (node (lf 846763051944411276) (lf 1080987063388209176) (lf 1044942872938086468) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 122606552743972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639371844329750628) (lf 7748371176069194350600) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227987) (lf 909817289648767012) (lf 3227987) (lf 3227987))) (node (node (lf 88859811120682653817520134) (lf 8265105207707556298792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438002440724053245970) (lf 105015306240048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 972888579313844232) (lf 16712130775) (lf 16712130775)) (node (lf 3359103) (lf 801732000922091558) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 13087653934) (lf 91267250389030) (lf 1335431)) (node (lf 57727649128457) (lf 1080969475228827712) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 12818677808) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 74774576070664) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476787339) (lf 105564391079976) (lf 111056043720752) (lf 11476787339)) (node (lf 63225878470707) (lf 8265123247394833252438) (lf 63225878470707) (lf 63225878470707)) (node (lf 794719) (lf 118760544133190) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 972867689397911572) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 119861129461846) (lf 909830484996472892) (lf 13745439023113)) (node (lf 106115557187757) (lf 118760074739724) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638257831) (lf 14967046260) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 891794097328144404) (lf 3359031) (lf 3359031))) (node (node (lf 1564823) (lf 9297996768450533867548) (lf 1044943972986585158) (lf 1564823)) (node (lf 5436383241) (lf 122606553104420) (lf 5436383241) (lf 5436383241)) (node (lf 62129722695761) (lf 846751500763267080) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375457) (lf 882795692287361060) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 846770194608521258) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 1117024660526923888) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248573974) (lf 122607492825138) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 738667307924226060) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3154239499) (lf 15033794656) (lf 14496399408) (lf 3154239499)) (node (lf 1548437) (lf 12818571356) (lf 1548437) (lf 1548437)) (node (lf 843877) (lf 1004418179181199434) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 765693305882492948) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 864776894657298456) (lf 103361878392892) (lf 12550627475)) (node (lf 1564735) (lf 882786897200971796) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 6051162634893771505672) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 118757188665364) (lf 3522881) (lf 3522881))) (node (node (lf 319523) (lf 9298140883638609985564) (lf 115455969345616) (lf 319523)) (node (lf 13624713357) (lf 882796792805621798) (lf 13624713357) (lf 13624713357)) (node (lf 1990771) (lf 801715506637062152) (lf 1990771) (lf 1990771)) (node (lf 3309933) (lf 909817292467552292) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9597689991) (lf 10469212184) (lf 93466273644586) (lf 9597689991)) (node (lf 103915460010125) (lf 8265069188806141919290) (lf 103915460010125) (lf 103915460010125)) (node (lf 1117015867454570708) (lf 122608163913788) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17181941948) (lf 846753701128798220) (lf 17181941948) (lf 17181941948))) (node (node (lf 10134659219) (lf 105565330604086) (lf 909824987438334002) (lf 10134659219)) (node (lf 16711606441) (lf 891817738707189768) (lf 16711606441) (lf 16711606441)) (node (lf 1892547) (lf 6376095824) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 81371108605972) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 1135012667535654936) (lf 107759924805700) (lf 85837127663781805736280076)) (node (lf 581699) (lf 1044916484390510612) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 7748299118475156291592) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 8560036937906308562980) (lf 3359055) (lf 3359055))) (node (node (lf 15369314469) (lf 8264925063722461151272) (lf 1044950569519480914) (lf 15369314469)) (node (lf 1071978770998018190) (lf 105014769352746) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681428) (lf 7748515291257270468616) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3424633) (lf 90167738859556) (lf 3424633) (lf 3424633)))) (node (node (node (lf 92368171745412) (lf 11544002588) (lf 103361878130736) (lf 92368171745412)) (node (lf 131403384971431) (lf 8265105228598277226574) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817045) (lf 1044942872669577284) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023663) (lf 76973599227916) (lf 2023663) (lf 2023663))) (node (node (lf 14295408787) (lf 131954281152576) (lf 1044932977870307378) (lf 14295408787)) (node (lf 138001394393259) (lf 74774576095240) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 1044957723190165586) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 7748479269057321205780) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 6420223628153316507676) (lf 909835982554611782) (lf 778273)) (node (lf 127008023109831) (lf 882795693293994020) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 738665112927502344) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 90166127886372) (lf 3359063) (lf 3359063))) (node (node (lf 100617059360903) (lf 9298239969427482083368) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 107758515421232) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 118756383260680) (lf 16577650871) (lf 16577650871)) (node (lf 3473791) (lf 972880884745601062) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p32752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93a129c1c904a509460e4825088eb12a423a43bd86d20ef21edc4ad07b50f6625683d887bf12b41ef42d7869a0b5a205c36b08150c361a5830c860f0d2c183430586960c12103c1c7040d080e0e382028413071c104425583920952209c36b082510361b5840c8403071c100438d86ce0e32228c4ab08a1113e255844e889b12ac22642af83960aba12bc1c904ad0e2e1b3838a870f0d9c1c3438986ce0e22208c36b082111262558448889712ac225447d895211f223cc4a908f111de254847688f712a423d44b9894e12e225bc4a7096d12ee25384ba871f0d9c1c752e186d64b82967c1c9259d0cd60da8334a46b12ac91a4579838e15e2988c125261f1e8c370c7e10dc11b663ce86d901ed1e0e3d487828e431f8439050218b1e16d2755ceab20414c360da835aa6174af43eb438f80de14a41c75309839618bc31482aea60f032c0638026a60b127c34f84b0a00f3b6c83c81531ca53abe7578421083a3c4a757cf3708524582207c36b081d3aae7558eaf0852401a755c421083a3aaa0f1c4d103c54c0e098815ca60310848b152ff8d2e123497b81ad0f560574376c7410dd912d624f84b486ef01141bb52fd8a3e154a97dc58b0b1213a297cc7a30fbf1f843ef52f7893e06b424684b09a9737546a581531ac934f697b92f902ae056469e52f99ac6054c6a4454f8a3e153a97bcd571a8605546e952bb8a0a4aea8eecf4b22ea107c8ee52f58cde19dc32a440f8ba2103a979c6a30cad40867599021083e403a978d08f1dc2107c85c440f81d6103a977c3690ada13a2184c34b06114bb602192eb80c601ea387c7330e1d4ba60728410a5cf149c97152e5803a01ea971c063040d4b8625484ab0815149e29385230d114b7e12183068543070c15052dd86d6039420752db8c5e0c2296cc36b081d1b163ce86c4a5af010404052d586ce14741c552d3838e147c101430b86960c2a968c13b02e94b3e2b680a504a90a261a78288a59b226444f829111514b2e14292c98b2e164c27452c7a58e45ac1cd9146a58f0e841ca9190a58b1a3c328521186c2158c90892c0a58700dc95f52c18382025412052bf89ee0dba3a4c79d0e914af63ce86d88db71ccc36d52bb80a2078a95cd2b9084e106c70852b99c16108470f463b89b6137431d52038a52480a95bc6b309754ad6353865aa5671acc0dc835a866b0cd4353835aa5631a4c1a952af89ea00bc92652ad811a497a3dbc4f50f6d4aae27c856103820234929823f2553486437b52a7a5121a8434452a586ce12b4255838e897b1acc25e52a38c26185c34452a1812a08fa38cc7e90e314a7e1478293119512f625381b909794a7694e84fd09f245ea94ecfa909ea3eaa94dc21904263d5a7f4cf73041e3fa294cd29922ba13ec8ea529989ea13dc8af529781d6104a167c345059d4a5628181e2a4f70d0493d529385a6480a948c503251f096c946c04903c504e62558117004e04e40d247118ff21c42752ce95041e3a92945c7a10dcf1fbc37352898c5618a427452879ef23fac1078da683c707140f14205838e0812901c1c724054a16099846ca507161414785b087bb12b406783dca50318c42018478a4ff1cf43d3c7a90f4d49f61998656a4f706cc1ab5279868a079c2c2827b030a0b4293bc04701be009a0bcc34b0c6e1624344417782ee062c0bc5259899e49642bd52758852035c07c41d589e60752939c6f90d871fac36152718b1e16e2937c1bd0dee0752936c6a30ca949ae26092698f761bea933c5730996178a932c77f0ff21b72931c21d03a54986323857aa4bf00ac055525d8436074a92dc4cf24b31ee43f487aca4af16842bb52558c8e109c2f15253837a00d40eb52518b3e493e2af8576a49b06f40eb524b8ac215da924c6490981491e05d816502d20692922c7450f771f6c3dd524382d602ea920c6490bc548fe0a581088d7b1af43ea85e28eab1d543f48742a47b006c00a807ca47713ec01d842906dd48e621080d901f148de27e81d6a46b17fc08d844ca46703e4918c6fd0daf1f0c36b522f82aa02c2916c10f0bd648ae094860d24531b8c3d487e4a44f16342dc52258b1e0a22911c345021a17b4168860d24431c7c3fc87dc8c2318b423c4085813602ea041c0850026020a2dec4a7097915f630886150d1115e628f822905aa01ac10344c18afa13042bc45b78b6e19c42de521f8abe15ea90ec2bd1e11486e31b830681bf038406f81a4a42f14047f0465f8e321fa43e843dd8b320f72143c34f050d0f86256859907c1197632e866d0cbd485600380012429482625683dc8e134824384474d8fd21d5235bc6b70e9900160028003242d48663f48708a427158490947b78c9215ea3bcc6bd0ef11ae635c87b6a42f0bb42e282a2a42b157c1d8471b8eae1f6c3bb47058e0a1fac38d52138f7215ea908c3b1241f1afc386520d8af6482e3aa92098fd21ee23adc7eb0e090a0e1a782828d7f1afc3ad470b8e0a1fac385520788624812381c7e90e0548161b28376822f045408c80268227045c089802686b70d241ad520380de081a1aac34106a948060c7819702e947fe1c983a11bd9074e0de81d2a3fb0a4446451fba3f616942cf907aa3f741f42d49140a3f30a4446c4e27844209aa69fcd3f23f200ac0178e26a3f334fc6a880351a7934fe0168033007234fa8fbc1b306a5) (ReplayFast.packedGroup 6 0x27844f7935b0bda1ca425287f6a7f31c0437a53f7a1320e5484553f5853a0b129f9d0c91c4208647f053f1891e27d23fbc5830fed4fbe3d187a50fbe1f2430686670b59039e07380268e4b12d49f387250f5549de04d81c924ed4fb6244848715394fae1f483e313554fa61f48aaca7cf04342f682d08aaf1f7409883150c4a155a9f2c15702b238d29f1c53514014f8608d8450a7bf12044a353dd836204a29ecc10d27b1039e07480e703494f6e0228080a7b31a5c987c1b1261d4f5e3589270a7ab04ec18553d3926a0f9448753d18b32033c1ef53b182224ec217cc2f9279f1ca439b532583664c922abc72705f115562aa84d10aad4f3606581ff05114f2e01f80baa7930ff422653c780ae07da9d9c59927654f1614193c3833a0b5a9e0c56b04a94eae9d5815ca77f010403e52d181720c9c96853bd817205ba9ddc11b089d4ac698a92b10ca14ee62098436a56f1a4495b53b7a60e0a229dac36b06d211da9d9c0cf05114ec62f882cea6970ed49d84761a6961d829d8c66d0ce24ebe23d93ad832e48229d5c6eb0e594ea63768650a74f011c05d53a5848a0a1a9b9c19708f50f3e1e883cf0a1e4dcc1d953a38a5201bc1c6535f863e4d7a973c0cf25cd4e86020929b004d4e7e89c8f010852441a9cec04126314e6e370873906ad4e6609e8174a64306cc9905397828e0c229cac7810f454e4e1aa815f27231bac39e538f8d4a4ce29c6c6af24e14d7e9b1824306b6062c0c7935e8feb19e43fa538b8a06154a9acc131062a4d629c4c10d02514e1e33786770cb54e1636887c0a7071a94317865aa70317e4344537f8b0e0f3a9bec1b526f71ac41ad42798b0e09e29bcc6f70b8a1eb29bbc67105114dd639e87a709694d8609d9360a6e71afc379537180ca01f29b7c63706154db635a936b8dee49329b4c1310622057a9b3c3170d260d529b2c48f0d2212ca9b1c2430cda19c418581970fe94d86121935f8fea4d7633c830aa6b704c49acc62505f14d5e35784baa6ab1abc99c53538d6216ea9a8c653269f1f5439b43a7874e1d443d2534d8f664d2e3c0843ea61f12d49878128a69301cc0f28234a68f0a0c144859304a94d161a9931b02514d0e06283d08bdf0dec2f88111087d160638c87ad054217bc2c087b08b5f161414885ae8feb090c14345afa6524c742d746ed8dda1fd29a0c25704c94cfe11b8264a67b018c10252b7a56e12ca99dc51f04094ce60db84ba8dbf14741ec41238dbe048a99bc13d08f54cd6311846ca66713e49299331a4d215ea997c3b507b94cb60a3863908f54cae079815ca65306ac993c69d06a94c9634f8354a647055476e53218d3e0d5493f84b2a63f1f242d847418d3e1d0298ec73f0f9d1b7e37386dea6371b8c39e5319a53601fa3e6c7a70f994c5e2c78286a5cf166414352df8a0214742a952cb8ef21d1a95fc62308d54ade32992b18faa1e82950c2171f014a6e02f806103494a160c487b480f7006c03d52798b1a16ca93ac691091e4c52930c41d1d9d49762c78284a4ab1cbc3d55247808e491a921c34f259548de0e392e6a45f0a3c93c4fe9a5363fa2258c69709614846019922ea3ef13d492a480389fa4902400c4f524c11ffe04a92108ffb0d3c96f47f9894e4ada3f7c34125611fb61ae92be8fd7158c95047e98d6216e23f0c4a125091f6e01c92368f9713f492641d5837a07523d4c03f24851e7601d92748f1b13cc92e41cf837a073a1abc34106ad09e61a38278847b070411e42418382090211fc1c1047d12ce24f84b285a30d1416841f7837e07da0f9c1bf03e507d60df81f483e306fc0f8427b868e09ea1d8c361076109de1a3827683a306f40e842a383860a8a3a0c34123ed0d4e1a0835286df0d741b743f786c60fda1bec35f06f90fce1b183f287f70d8c1fd43f586c60fd2236c4a108d90f3e25283ce8de31d04378473f8e821cfa397c7410e5d1c963a0872483131ea40c446eb8f521baa3b2c7a90ec91cce3d4878c8dc71ea437140118e66004238bc7330e2d1c0639987008da31ccc368471d8e661c723ccc79d0f311dbe3ce876e8d9f1e74367477b8f3a1dea3e4c7cb0f911d8e3e587628ea31f2c3a847818fc21e023eac7ef0fd91e263f787888e531fbc39447b18ff21ec2360c7f90d811e1e3fc87868eff1fe43bf475f8ff21d7a393c7f90e4d1c7e3fc871e8f871f0c3ea47978f861e5a398c7c30e611e563ed87948eaf1f6c3ab47158fb61c52365c7db0d951dae3f5876a8f5b1fa43d646b58fd21ad23b9c7e90ee519ae3ff866a8ff7200c33547f78ff619aa3dac8010cd51ece3fe866a8f631fdc33544cf8f62133a3d7c7af099d1eb63d684ce8deb1ed426746f38f66133a0c4c6f303111bc637a81888ddf1bc40c446c18dde0622008c6c100211aee35d80108d6b1ad400841d7837a13d40eb42f786860bda17cc34305f111ae250846a887b128c21e443f894610fa1e8c4a507a10ebe1b083ae87670d841d943ad86c20eb21fcc36307f14c5624f84b0a60b06cc982437786ca0dda308c4a90c214bb611192eca5c7071c97152ef83924bba96dc34b25b54ba61b592e8a52714a4949527b8d3e49ea960c56325814a5e2e89296a4770d7491d525389f2494a940c4a9250148961a79224a6271404903521b8696486a90bc505242d0a161a7828485170d3c145424f8392)) (q (ReplayFast.packedGroup 6 0x322a049c093056a2d345f28601007a51240f18c6b085248ec3a587470e021f0c0e985e1041a170c6074c6b807a51240f18c6b06de1d2c38081d3041a3092635c41f1a052f96a248be5083e10a46814ae9807a2ba25f8c36f248a15da5f2c34d06920ba401e8be497d3083c0e94be584162ba25a6d449169a2d9c20e8b37007a078c1068ae8978b1d2491d4b8384660d341a488038c360ba2049c2b5100651240f18ab918de2cf401c8c8b0126074c236c20d17f9024e2e1842101b20d8c0f181bf067e1bdc37f86fd0ee64af43e183f707f248e407b85e10bc617ac0878623091204cc0d4868d0c1a48b43f280570e66062435a809308d92d1e2d28c6a966310842e1924095f30d2c1a7946695d32ba40e94803856a200c57c839d168d2be6401803d03c608440ea944915f20e7466a4af98dfe1d2420f836e95d3514437f480383c608440e8880319092b5e5f1898f84de2ff2401c6fd0f86322ca248c6f0b860ac415a8c41167a108440148018ac220023ffc08f08d20eca0f1cad70ffe263c5988ae91706483457c81e30ac20e5c5f241e38ffe167c0f184f317412be65748b83241a2fa42b08af89707078c3ff84f3131e2cc45c18c971922167c2af8ba183a22e2e934857697071ffc1cb8cb90abe2be63ff81e309e6074437d87bb24ae3022574c7ff03c6263c105821b043a507c5684ae5959e1bda56fcc01072e302256bc98f0ffe2cc4657839719d11ffe0f19473131e1ffca0f820b183a34bc27c8ad703a21bec3dd8ae50aed1ffea398af928e6263c59887ff19552b5e2b0855f17e2483466441e383c62b7c56b4ae58b4a338a56fc221131d088e11187be95af51cc5d0898f16622e0c1cb8b8a959f1d341d842238d9e518a0f1c22328e6263c598941f03c62e845c1839b158d078e1a5834f131e0d3410184db0402006c12b941f28e61a1c33a81e317e22b3c5ef85b528f1078e4c7941f28e62cc40f18cab15f21ffe1cc8ce283c71ffc4c781e3069e0d341a5820309b6080400d825715a70af413347ff931e078c5e2941f28e62cc4343867504be16d4a388adf15b22b4c56b83bf05da2ba457283cd0ffd51c6a38947917ed51c61a594791812307c5fd859f28e151e61a78349043e4b32a38c2ed11dd088ea39898f166251c41118ba107262e0aa38d471131d51de3239464a8eb1934a325473931e0d341a7822925a551c65989471131e2cc41ca839f192d51c656f839115d1078e1a6834f0402004c0f14acb85da28520f1c34d069e078c10146b986960d341a782511596093a111c223283d14f635c853ca8df037435a546d86960d3407182aea8d748a409254698b8a192c2f14bc586960d341a78201040600745e254678136095aa31c08d015551863a5870103a948361a5834f17b715b4052825697b300bc0ea4bd1a84e47da5e5c56307612f1626e82ae977b03645dac5c307ed2ec625280c503112db63bd86fe96630d341a78b058a5201bc1044acb89b6006c104498f931e2db45ec84f917622f6c9069461177a263c5b69463006a2c145ec8bb1033219f41df847b178a00bc565800117a22ed459883b308d22f2c21792e909aa0ddaa31cbd928c22ef44c78b6d28c62c141df8bc517b6519627c924d24d2487a5edcbd10c8e2f6aa31cbb1131e2db45e892530df61eec4008bdaa8c32f44a30842317b551864c78b6d28bf00f427f945d86de1d2c380924ca8b7023ca2654598b3e15daa2bc44128ab01941c65453812a158c1d94bb597a2263c5b681bd17b61f6c5ed8bb50dfa1f0c8fb8bd8a8a31d241b7544f8e461b8c092544d8dfe1b3c057544b8dfa1f0c2ee543d8c020ba25dac5c5287a2ed2a24c34b069a511e07585d1055d50f61a5834d0b7e170c15780eb17954cfe053933ea627013c9894bb18ac250f45d845758f7615d2a22c1cf288750ec055543786960d3ca1b4bb980a22ece2829204931f263c0c88199057a0b045dc8b3117662c140b78bd582a621fa5d9cbb3057a263ca22822f17aa2f6c5dc867d0d0e19d4a21544580922f6c15e8bb9131e19f43438675252a2f54a21c5b517b2195c2d086491481263e33e834b0cea0d3c1a481d903c2263c947825f17662ec45ec8bb905662f6c32b8bb50c920bb44f38a49051a29724c7cbb305822cc458281d90cfa06440cc834f06920af45dc816f17b6054ca228983131e0a3c4d292f328862f62a22c1d917b62ee433e8675069e2f6432b864913260a344c454438c92269aa20c4ed24ad50fe04680aea87b0d2c1a785590abe095c0528bc4a8771b2c37d5429a852074aa1cc501240950de04d824ea86b055407c5231807203dc91881d2a867110496e5431888250be28e838ca85b172c06e83f6a8574934a14c5e1284f1f0c37e5425809e4812a11c5c50bc150862808376a83f0d341a78063040150761a186250f614ef60c781972779506e38f8734881313741c58408a83307240e382848813102422854178c4a194a9d2c027260e4e92a0ac039039d504e1438289048e07f427454118cde113aa07c18f24114dfe062937ea81b19fc2da540b828e18e423c52b18d224ac2a04c6a50975501e098862505ed1fe60dc87f8a80b1a94194865a8bfb17f416b540386620d6aa00c315142d4ffe247815ea7fb043c2f5843ca7f71c8439547f79f32375c10c907c8e5318941a1868f130e) (ReplayFast.packedGroup 6 0x2d841608ba4802334dc27d836f0e8e1f0c00885c30182178207ad2f90c19030625384ab0c0251c2008c0c11a6e13ec1b787470f861d0c38c874b01ea2b04255849d095233fc1b59297187200445b094971a2500462e286db09f60d743ce80d70bc617840d481330b920a8c150848908d60c54086878b0f1e1c8439786f127ce00449ad40c19a6e13ec1b787470f861d2c36d87430e320d7407a8ac1095612a4a498cff06d64a5c61c81c30b8a3494689949716c21e7406b85e10352054415080c1091e178a060c4a70956127425484ad153e2a0c08893fd01821e043775497885a5142a4ac5c50bc5524e69b84fb06de1d0c3b985c307f203645b08b03056a30e2a48c7470f86523e25384ab291b17843008462a54b019495240c3885210740618b60a91710349709489802e13549025487895612b4a0654858d7a1d1aa41c42f28a152062158376a8ff138c209547d894e12a44db8a9b09062a72a3dc4a9095a51e6052856d0779264601d8991247550f600d80ba98af344c4b8c4a709561172061d45119fd030606080c30d6925be3ef860c81eb03d45b08d371a4a129c25489711282041415f945118ae33fc325841912dd03d669b8d25094e12a44b889410296064c0cd80ef084e05cc15882bd065a30e45d280d70b8a00e427e80f50da61b5c95e87190dfa1f5c15081d30bc20b1c105943ca8e712ac2548b16a61712ac25484ad070e0e2426d801b077925e698585e292e319ec3398654928325044bc8971091e25d24bcc483091225e2a38c4631a2526464c8874a84f3031413c47cd8f9a16c298fc6850ce616ea39dd31f0e7551b66898af507463372a2ec26f03e951660728412a8a312ac25480e508192c5e1b59296960f2c5c1c78b06a81b01941c453e18bd6043c34c83570e721b843c087df02524f7e21f839b0c194e4e4db89b1890226c29c8c639028e0c2a4aac317062a25525f8c55f09ee2fc22e4c5c90c4a0a8a96dc49f0916176425892f90c11250e19292da928325049ef8942a4830bac12a520d80ba07d2697c5510aa616349514d038c36154a674c51f1485338e047944299ab03e4366c6d70d9932e60de87010fb532be33c847498f3191c5cdc4c10f821c049294b918d52503430e4b79a4b651625b3c15324712d663168474969b192c4db47058e0a0a8a598c21f1f092b5e1368ab384ca09ac1908256949b023c0554a4b88ca292c3548688949711942fb845c948b2cc40a987d7257a48e2521c2d3040d11b623681d293231b6c07b498f87ee178421d860108c1214605180a506151d6e2ff93e08e0f07d414c87150e0d1b9610681d288db1d6c37c433f807a13fc1b7423d85461e7418a85e283e7016c0f9823d131d0a5e34c83530122182211ec41528bd07ce4c7841500b6024c0f18c2b16222cf40f982c9059611b45a68c85191600e40498c2b01ae2c445cd8be3249a1bfc95e80f901ee06a437d87150dfa1f0c37b87190ac20c3c55c81e3037e0cfc1a783490b8a0a8c2f191f705e20bcc3218b7902be2ff411e88510dca08342c0829688db2cf401c846d169a4932236cc4118562cf406b8039132107ce0f1846d007207cc62081cf01ae264620a86ff257a03e40ab8c7883e700e406b81e3132207ca4c7cab316b2263c59e4a0985421c1638c86f683e7282437b81d3098612fc150870503e5282638187191721263e02d898f1916109c63c499197362b5a4c7cb11131e024c61581e31622290c5cd8be301ae0c3c0df834b069e0d245228a4b053e322c504833706721f6c6428991149a1bdc0d586470e322de2504c34f1411263e5cd8be3131e078a521cb9b17c6078c1a6834f131e290a5acc05b28be2d642128b6697574cc40e94b59a8be2eac5ac4b6788462d9a5d5c4291a512e9e0d593928e571f7c3954b9b84ba50da5bcc2a305e2057c9c887ee96e31f7c3744b0381ba2c0a596c4ff007a4932581c5cb07f12be65d887b49567024c1624a6380160a8a4cfc03d28b91c762b0857a81231cfc3f3405b81262df4581805b01211c3e5318a650906267a048cb7b16f22eac27d85c5173602445b88af9174e156465c46f58f861ef2048cbab1736171427d8b7b0e1e000c37a80908e1f0bb42e282a30e321f442f186f58c922e9a19ec2a30e3a1bd211ec1e3067e09cc13a928480b7024c5be8b79195e0d2c1a482bf165a2eac06b803b0b8a016c11e87d7257a03e40a58cd5067908f627d803b06960d242f1863d067a052c07c86d70e8e0dba02dc5c509f600ec187835d16062acc0f1825d174e2dc45ba856104de016c8fb823d0e960dba11ec0d703c60cfc36d870f0e3a004407c80f7047a0a8409881a9021a338a02dc03b00b5338e36086e502bd33565d585c509f600ec31e80918bc6016ea2887d6802306fc048805b002132be15f8b2d08522eaa655c0e502112e6e2118b9a97cb11a41fc4bc58a3a515a5c8c1f309920a82049c09305662eac04982b316fa2f945818bc528da2cb4a248b9119562e9c5988cae978b2f145d34cc98d6a1b4a5e2c4e315f22dc42b09449172210742e18bc5165a0ae45bd8cb98c92178c3e987bb0f6d2f16a248b91083a170c5e287d70bc61924657c2b116f532ae5e287d6992f096ca1b4c918e0607d2635c5e1261603e25f2c09317ca13ec1598b7c97cb024c1598baa8127024c27f8b4d89fa))) (q (q (ReplayFast.packedGroup 6 0x10345718b610b8612fc566802f043a13cc25384ab082a315c0e986fd0f865232206cb61095612a41b592970a1a2b0456e841508521034970948915052b7625f8acd043a2f6437e87c318ae1714279948e958314b4554949718ad2a0e25584ad15b927ee4b88c568fff004c9024755895612b45a844bf93f6137c5b08755290e12fa3aac4ab0952170c2e28ae3252e143225fcb73170e06f45e1806316c213bc4fd84e109be137426d84bf0a5a1d5456080c115521ffc5838041153e2bc45718c9506c61eb42b18be70136009c0718a830a192b065b98b8716c200e45e184ef1806086c0e986fd0f86315c2858ac118c6180421485e08eab2f0c27786f70fa21d5401c81d30a16318c2148b4b8a7617825a2c043010127ee4fd8b5d0a192ce621085e09507070c5414ab58e32070c3d682a30ab24902541d47b192a0d840e886f70f5a157c65949fba54a2f0c59d89fb16e62e1a4fdc7551786089c03184ab095213cc01c8c030436074c37b871916f216fc2e58ae30826005c04049f193f60f8c4f847ff8436300a3aacbc30a5a30e4554450d895612b45a544bf8a1e1444284852d18ae2dac5e08b451786142c56684bf0eaa2aa2285c04517b912fe287851116c2315c5b58bc1156a143428584bf099212ac24e84a9005a2a0c59c92630dee1bfc37e8773257a1f0c5cf87ff15c52e7e06c842107ee03dc1fc85e10bc6043c302862326992a0e287851116c2142462b8b6b17822d145e18b9f15c610845414b9f8442129c25584a90856103400e820705ba117a541c5110a1e14245a28abb16c212fc5418b6f82ae192c0614b6b8a1e14445b78b6b08522d825b5c50f0a222dac5b04b79858e0b4c61780d705412dae5b7803b0a1e144428484ab095a2dac59c83a1070e2b345b9d2ed17852aee15e8c44956b12ac2568abb071e2ad25b7c50f0a22315c2968a3b15522ce4a4b803d15c62d8420e8b6b897e1324298853328512d96a1381d296bb521c5e1822700c6290a5a8cc45071e2eea5a5cc2f071e2eda571c4ab095a2f341c78c9c959b12ac2568ae3071e2b325a2c4ab095a0e1a5a0c21d17b12c1e25584ad160d2cee11392e2967312ac2568b44966b070413787ea965f026c1294b0180c64f6a578c4a9095a02741de4ac59a7634b43268c5e94770b045ae8b6516d6191c33d86730caa28ec5b280110d0a19cc59c85b50b42290251dcb5d16ca030458080110d0a19ec339825f1676196c59c85b50c9a28ce2d0893690032abc1f18a9287e3056405740c196de2d5c1f88b2f018251ec59a8a3300222d745788b6b147620045a087bf0a0a0ddc36792ad15892bc65ae8af109da2dac2b081c11476191c5a0842b16a20d8c5a54b6f94660fc406082c1173251ec5b98b9f16de1d545c04b6f94762eba2edc6470bb52d2e2e1925894770d742118801248a4b0a387c2ed0e1d1c1e13787069467004451980c0946f0bb4325870e87e3030400883f114672d949858cb3072634643aa8c8887e328ec59c8b4b018251ec51d8011039a029c34286730b6a09941f88c11292e305a1f8c1bd09e60fc49858c0287e315842878c0d06c612ac254859f16f228cc1f88a3696970304a3d8be114770304a3d81cd014e099434286730b6a00443c686fb0f761bfc367803509e628eca318bf29477129c25485a124ae130451d8a370ac212045f7478d806a1e325a2c5110a1e2cce5b7838f170d03060608aa895e312ac25685110a1e2ccc1c78b44955300445a58397168a521c1d18ac48fff10aca45478f802e4812060c78f01821ffc5788755290619cc340861d094e12a42568cf708d22aa454383e319b92bc60608af1002251b4a438ca117130e5c66e4af18c02129c255843108b51ffe6628755886225c2060c78f00222e94a4b80c106ba13c401b8c2d0eaa32fc66984170b860dbc3a187ff0f5a06f40e18b89057630c23ffc4ab095a14442878bc7071e32523aac01109e21d541d08af08eab00dc20b87ff0eaa0dba578c011292e2bc4a438393193930b63c78ba5018200dc00884f1292e30b4683842306de1d1c3e18c6898e71b740944c69a92e341c265948e985b31a46168cd298d31e3c5d280c1006e0044278841706de1d0c3b9872f185a0ad461f4c2d89961e3c5d280c1082e00dc00884f129220dba060c0c118d12f0625584ad0a22143c56ecbc1071e318a060cc8f292e31cc20c8011011e31dc631839b15ba30e45e081bf00ba0ad461680c1006a0b045c04c77a92e31cc04784ab095a0e3c1c48bc100aa01940df8add0056030415a8c2c81830d8439780dd01812e9663b878f002213c401b8ba506de1d2c3808cb705822e6410881d4996f004462b8bcf187232061cd8af498af12ac2568bcf071e328261cc04117bb089c9754ba58846347a5b0c4ab095a2f741c78cb6953f12ac25494588f1f1e3c54f878a964f019496b4ac1894e12ac2314a9f8862343a541c4ab095a14442878bd3071e32a23c7c9711a1d1e2e05383c28e5f11a458145c98c9a487a0a8c7df0f65030e2e189792471004669b86850cf619cc25384a9002232040618d131a4a315c2158cff19ce0efc6668d330caa16cc234864727d22aaa061c0111902344c4b88d25164e129c0c9819b095a10c45b0817102aa339c44483e3111d03063bc86ba802334dc008841501850046008803b007a) (ReplayFast.packedGroup 6 0x315462882b321a2035c2e285610382168c2d2835d0c8e18fc91d87430b021e7c25988be9447140c50f8a230b4a44a432491d282a30544306498b90a2262c0ef8fe1046635fc90b8f631f511f1e2f685ad0c1a1f7c3e34f63873e3f224c5c8511ec6262c7f085550c363f5a4c5c6790ce2195c28191f51eca290450b82b30612062c09d835b13160c5c50f4f658a06290c33c867105260acc7b2835b25c24b8a7b2ca230c9647ba7b1d1410a063e62758c5a91f9139064eb89d49393272c4ec831313912b2e9f385ed0e3e4d32521c6790ce2276452189c91ed6276452189c9031604ec1ad92da94870c4c18a89cb261a25f2428cacb10a2077c52185a90cf219c475883710cae28ac5208e411f3619347ef4f5580ca0e2a521c5a903be19e43388a4306e2195c7f28a2b148239062ec82e5147d290e0ef8eb090a32b2c2d486790ce2290c4288e4113aa085410f8eb10cae29043248d810a163d8a758c52d0a0d39062d484d113aa085410f8f551ade390494b933d1eca09b42b094410f7248643f58f8f077e0e747c648518b5219e433885050cae21444ea8a17148208549ad8649073a403a428c2c10a0a16a426989d5042a087c7588ea91ff2400c01d842924762fc43a28ffb0f760acca2088510ac24b3c7f34eb18cf219c432b8a4125da498a521c5a91d623e6433c867113aa085410f8f610cae290a758c5a91d624c2a7fad2cf07893ac633c86710cae0b0428289d5142e0854175935b205a4034758923b05661d0c7fa871926cf171406b82a2a6b7134c9ad530b8a0a0e74886529789a6134494b49d78a6a275a7c4c98b02763dae15983089487134c26886711afe018c99e8a4304fe4c2c7c48f6b142e4b8c176829314294d9607c9361801602ba9adc2b3261539067cc8e410b42275410f8d6f267a09b413f8f650ac2334c3849440a68f035c57152db93b225f418b89caa4c737643238dd295972b2c93192c325b6168452086490c9a4d1c7e2534d8fba18229a3c505045a4aa68af83a11c0d285e5208a1725520c4c9868a1ea5b73f24282822d22ba0e8470252639f221414116910507423732565d26315964b6a428c67910a20c1c1848253028e16642b2529784fe081400d82529597134c33c8671252e087c9a3930b0cae2b2a9a3c6790d0a19c41699189056635d2985c679060e0c2413f80a104a54a5e4ea85a11f9214141e44acb89a619c49528897252e4b8c565827f04a14b8e986887f11660c544624acb959616845208a170626287a565d0eb20ba0bb45658a16a4c7498c96dd2c325b54b860c58308a5b7225c10a901d1ffa16845208649203d4b0e33c86710cad498e29684d309a2498c102859b267a019c03783db077e2eda931c4d10cf209fc931830706164f545218099002602ea931c897043e498c024803f1ae9498e44b821f24c54aa64c5940114812b2e2d08293159643aa94bc21f0cf21a14338912b1b9a16848c482dd0a7628fa931d2a504fe4a5c93152a589aa13441698a43003a0aba94bd2eb1b2a38146dc85a105da285a931d2eb1b99030e21080c2974313e45d05257a8324e92928d2c92825490627c92508bb713d42ed52378d1a4b6a522c4f5148948ce01580b0a45f06b49ff45af8d3a16ba8c4d41f246d452e01a81d2a29300e40e94add88362b725b3c03316cd3c7601b836e9be313b49284bb1868e2ec26f5c48327d9376e19393608963127c2584d3b8d2e488a69bc315280d34ce21694329a5b18bca024d2583564d9a689c1b72731343e0d6936499ff0d7496147eb83821faa3edc1bd0fb52f5e2f6922e8eab1d545eb4cf7872e0e747ce4ce7872e3eba4cfc4ff084a267a583c421160d334e0468561047d33369a3824e997f17fc9dd4cb78a32146c3444cb3836a500a654c5ed059d32761219390992b026c04b8286991f0ff4644c13d08f131de0db84b898d324a41f1890898c735841cc8f1c9863384c1cc918e985f011403e4c2d8cfe19e42e992fa89bf137c26b854c982f01b41c44c0398060e7c1cc9146980737b41c88de097eb06540c681708813007408a8408921b243448583e5125d15962b283bc921b0fa41f1890c97df08cc0414be58a420e2a5f0c6870cfe12ac08c844f178701a40d24bc1884610a47a34bb797c22edc5e1839b17812ede5f08bb71bba0e5c6f24be197c22f925f3c22d01052f865e18be117812f965db8dda97c32f0c1d1914497bb0b74172820297b33f1c1cc8fb297832f048ad4bc3873e2f0a5e9c393073a3eb25e6c0d715752f2628881f4978f45348a7864722912f0e1d0839523112f061d1839922952ede5db8e03072637aa5dbc39d072237c25d2c1e3041e08345684b9f835e04925c3c1c706ce14a49444b79835606bc42f4b738f2a1dda2c8c59109d12dbe1da8b6ba69612ec0c5818f08f619e49044b61813609525aec6710cf219525a8c6850ce616e2599c1ab26d12c1e01c80c295e3334ca3d8bf495c717141504add81b22f92566c16d013609749d34ac182aa2aee01c923303a52a0e9c989b293f71dfc3ee4755881a0e5c5e4450d845a020225fc1bd0fb64aa43f5440d881a13bc5b0440d897e2b34296840d0a1a28ec01684ab095a27ec20a8a8316c2315c2158ae315760e3c5e98b6f057a1d5255dcca916de2aea541c4bf159a0e84541450d895612b4599440d93f6)) (q (ReplayFast.packedGroup 6 0x206c40b84e8a99f176432854cd87c622daa65c09f04a5532680b826f20ad531e8e2915707264612a62c0c507a304441e846ed8dda0572987c10f1ff50f461bd85f107a1363610d820d1b191886348930e867b18840f6833ca987036455d54c19eaa08d29ecc42b08a1406e9ec8fc7041a406a9ecc21b042a3d627afc21f042608647af417da7b205f42a385b6a97f51ac30454bd8d2e12d29ecc17d0b1e4f64a5dc897116a0a34457505ba0b60e8482154b782360b5a0dcc1b928114f660be82e31186163443188b71ec652dc1f193d929730b6445854b78ff222faa5ad1d304363f2aa59c10d0dc21f7c094821f14854d269a493d8a96301cc11a54af8362229a3e3c5350f8d52b603283daa9570e447d354a98d22122c98a54a7854a0b123b0c18b08f10f463b083d0a9170434a4554a597a63f1a932c10f292e499409454a3891e0c5c7b54bd397a63e7aa4bc10f292d52867d382191bc9526ea4d821f043635d2a4fc10d1951527614e8ca8a9373f1c10c8e02a9331a5c392549786f6524e2f5843e8e4b06c439254918d3612d29ffc10d02494b1e9ff86dc830b06141e851ffa58e47faa0fc535283d523e42888c0a91b35d47cf83a11f8d522e34f930ea91319c425d4a2587ca0fa451254878bda043491554838a0237a2a38c46507fa118aa36c147027e1042572c03d15ca074aa2cc12924521822a1ec703059d1d7e137901c8e9f0f443af874ea867157c5d0542987d222faa0fc6952445506e1cf8e20a82700f40e94c9199221bdaa03c01d00f9501617288c29ce7176430741df873639ca0bec17d05c2077a906d20d1c09462e70291d10736462a2bac5750df548368ae839523150b3e28b920c83bf23040be81df039a0b9416d88c310c614d434a88b10bda043430687e50fba1f9c371871f0e7e0b3c45a829d035e2e7c1a980ef061e0b12a01c3e5116d500691188b0a7ff1c7c16853ed83560c5c3f747898f121cda9f4c035129e518a9edc035015a253ea1d81d28e0b1714382417b945603cc4a741638c3615520b0c16102f6058a7b2cf651a1d05f60ef88c1112e3fe42cc8581116e1294106821b0afe04ae17182d910c6230c4588695068a17b469d93e7117e1c8495987b3063a0cbc45986251189049e095817d024d06060c0815ca7ab0cb498653bb8852517a7fccff9118116062c088c0a74b0e2c0658282a7331a647fd539380d6081a9b4c2e508c9339e7e18ce71fa9059e04c8166a6b7018422840f58d2e03d29a6cd791f860e7c7d1534580de08126b5cd6b042a35f27adcd7904263d6a4e6c699035e273299ec6990bda4c2e0d792e3a5c60d4a4ebcd7513ae3e7a971c0910c19294e087810d14a54b862b283c0a3ff38548ff8de0a5b70ff42195297a3a616848ea498b8b4245722d1c98b0b4541068e285a1238d40b678b8bc11e9d262e2d485a51e99168e79985a11e61077e2d181df131640b4170830f143e0b9451f8073129e1a640d783530e721b84094810d05b6284a816c0831315400e2f6810d250931560d783e318a9262e2d1898b20060b8482082e12059498e34b9217836212d2816c2e3147e40b44ea5189802650f2801c5a31316077c1878a1f20060b9416d8a3f1426253c34c85ed035e0d4c39c87210fbe4f9c0f282350a5a1832801c5a3143e168c4c59003208315544ea861b129e01dc6bc500383be168c4ea898b061e400c51f902d929e01dc29d8d7ca0070b74509894f00ee06bc0868d7d0252085436e86e10e3e1ce4168866106a5059e0b380ba9ff3225c14788ae8e1749143f641f58e1607d27b1c077112d3d8622983869d63225c03b886293af0e547d649d19ec635fa4e6d3e728360d4a2d6c9d11399168e4c585a305c20b8c16c85550cf21a1433885070b5a462475892171ec208544eb45ad8a0e16b4758c5a50b423f1a2d6d2171afe087c4eb45a383be262c058900304660b6c431857f061e0afc75880b10a023fe42d685a51d3615fc18782bf1d6202c42808ff90b5a16946ba85a3061e02c47fc8eb1024222d41a987390fbe230c30685ed116116b67d48ea11afe0e7c4318121205a1a742d6502d944228443e3c6950f8d400e4c580b11ff21552800c02d1ae13fe630d8ff91fad3fee0d793449ff316947e140b19d6202c47f049d186f62742758c5a11d613f9e0d78c549f3706b407a4f8fa62212d27c6c1b318a916b62d6931d06a53e2629d89d49ed74c147b2d27f0e81315634f93750e81288e01080ba93170af40ef4851915e0a4445a41df90a2077c4c540f581ea12d2394c39f1f95077e33c86710cae077c511872898a319244624a438bda18324b7c5ed12dd02c62d28fc6815b02c400080ac944723042d288c50c923f2a394c1df0cf219c432b87291f35285e03292d48e5323143238f948b0322d4149889683d30b8c2aa41df8cf219c432b81df0a0619e433881e91446160452182931482285c18b8f888b03450c2c08a410c8e44ea2c0c5a5225107a633c867106b6062c0f48f6b25c507a628191431182140c1608f050a0a442c338835b0316069c98692b309d616942d188c50c8e18fc91d87430e8e1f0c7b2856f0a06410494b9001037e1c64282910b05823c14214835d18aa314426984eb0cf20acc16c90d10612171406b858104a21eb42f08ae305461e7c2cc81e909661ca27b2c2c11e0a) (q (ReplayFast.packedGroup 6 0x3f4c8d691e7097e41826c4d2190e06404c1cc8d97292e3622809d01322fa2cd482654fd907e20cc413812d105553ee8e38fc320ae53d62b08ba0a9930d94025920525f60aa4616842f0589296e01281d929da00940ec8a5b0b1a148423185b70a8e300c0259205077e53ec12e832b067214b42318229057e10d41f694c9186253d4a7e869707c61dfc48354fd92662484447864111f953267e194c920ae468c79684bf239153ee05a81d904c607249e286790cfe151c60183650096481497d82a9058a10bc2e954f98b5234ea52dc02514b6488c2318ded274653de0ec823494b7118ca7b802503b2296c11a806f180553de2cd846318060f4c1e054f5926224e424788929ec70c847b154f383b253c619b826aa9df02849e254ed84ca09ac19094eb97b60f1aa69c5a523dd534601e80391e2529c63758b3294b31a641a949a39346296418a8a70a97b44ac2d09128a96752cc2d485a11c0952ce70185a51c411dfe2f5877f27f94b8e34c92e292770a440d781ab1275527633c825d06124f12a4bc26f059d4c2e34c930aa8d7016402b9012a72f10042264ae59bfe455c8e391a3239200bc2af8ae503a6025437d90570f7609743db91249bdb4e5ca3583a3072e37b2a35ce1507324642820d0410b5216948f453df962e10d2811d06104de408a9e2c56704ad300e6018dff22ae0e548c253979bfe47141cd9184a50319e433883390cad488e28087c68a4314841c34a5b83b208d416d8a0292ef29d44d2831514b5256e0d581af128a0a4449d495192ee256c14889509eb30ce4979460fa9b2183a2c9c4630cfe11442c9836b25f5361e2889012943b0994135832704ad286e0e481c504c92866133830904ad166e34386790d0a19c465b87c709a6166a501c6870cf21a143388a028133026404b81a49427012c05d4a0d802600540684a0b914e0f8c450443f80d20e2a0c2c5eb06f6061421f4a038a4e08224eac2a929c5271e010810890970ffc2314849828e4a0240dc353292e1e0c39e48198bd6043c40ad46b0c191ece34681a901e61bbe2ec94bc8b27164c228412b8392071c0e593c4804b04ac17280248257009409582e3297510f66c382191eb10cf628c8550863b007c1c5417d880e174a088c2191b11009643188c3004a04449aa833c825f1cfc0d7835282230c74088843c825b1a64a694111867a21fc5ae812b297605f4462812d03521a3418b83530e721f7c39a949d0b7e1634095857f05b6044440a8819116e22c425280c50bda290ca0e860909de04ba088c721140604340888ca929d6282a096c1a90b1a281c424884b14320d1c97d80c5025a163450c84a505b6286c508810d0ddd04b6096813325022872320c10f0bd606bc34c83170fde3fec39c87810fbe4f7a21ecb5d10fe04ac18e81a929760b6c462868d117203cc2ec8181297a284219ec6411181060607981af062e12443f787390e7a1b843758180863b0094959832f103600949598641025615fc17082d9063a0cf443f88c503521a3445983430c4a10f445d84a30bd652cc3d9443d8b16163433f843d29390cf65068a4113aa284c34681e71f12488a097c5ed021a0d1c34681a90e3e1b043d893e7195204bc19e481b804a06e401293970b164acc09582e105b20afc15e820310fe22e446281a901e61a342ec881b138e52f608685ed297d52762c5858902fa53429cbc12b05c23fe297bc18d08993d8e154939690373a8c1068eb28b273d8c22740259186218c0958025117e52ec320817d1182206c40b88b50b1a4bec16d88b1021a17b497b88b9299a04340d894bd0b261e8c45d8721293a538a0a7c6970362127ca5e8f8d1f1e1e7c0a786c0a5ef1a5c0d886790ce24bdc91b887f118a0cec32b4a1b8e4221244258a1125f604340888ca9143653ae14e94e2804b230c01288bea7ab0ffc22640258ce24f5443182e110fe06c434b849f025605f47fc858d05b2009445788b1116622dca598347021a04c406286eea9d30cbc32b40258ce20c74012818b06b552ce44b94b3116100962c4867906120c2c0e582a904a6009497d54e78b16154a428c1b10bda1a5424793150f461f7c42854dd82760c8c97cc2a50611250e97c860a8303060409248518a6a18323e3c5190a9916462ca85908c8304ac2ce8ff905c221422c9c1b30d3e12d408887a2887b114ca6e412b8b1e04ac46042ef8d1a1764304412b82560b94431843d11861a5429a8599116e12940be85970b265344a01812b0afe0b6c45894d3068a04342f687c714861f743f3871f0f621cfc65488b511760a740d794e306a622e4177864129ce22cc462887f0276250aa69d4d3292d539e08681af0d3a19e433880f3173e1b8439c8353061e0c5c32b88c4a9cb1154a6e54e38cf219fc1ff85d2a9c314d452154df808e0422a6ec3ff29b711342248119071553661b583670891535e0e5836b0ba213a221ec2e10257163c0958580822317c408886790cfe1e04390843ca5ef06c4079931125ed535603682d6a9a717ac3bfc77f0fba18327b1c3ff08c904ae2c7817d0b2e15442bf94d305c64acc4318f6311863e24041889711822bec09582bd041a35f2a69c58f10c63d8c041817d0b2e15442cc890d1c063e249d8c2e311853e2629a8f888cc308647ea460f822e113a21ec43d27620fb414e85d28c17183c330860aa9a3) (ReplayFast.packedGroup 6 0x87485e504d8622413282dcdff1f86083c80b4d9985d20ac4a5b4d939e2e0e7c6b2495b92b6364c6cc839d1b29256e82d83a312b54dd69ba8dd51b8e0e746e65375a6920e8c1d09104a693442c1cf9128a65747a48e383a31c2d4c9e8548dab074642f298ed31d21514c962af9030a63b36ac1cf90868fbb17443ee52b1811a5112940d43b039d49fe01c8d58a4c313e40e9525589ee4a72808c05900ae4042728d0bf206a430485e8e51212a3df476c906909da07042b0803306be143c9bc924ca1330e548484a71a4aa29c48458391213149568419091072642b28fcc44108b91cee34e873b265141360988ba683bb07140ee8026a08f11949ec846281231a640488356a02706bc7cdc5eb25c51f36a4885350f993ce629a85b098ab3ce420e8f1497c342f4854839d210d2b969308ed694e30e5c1ce908093ab4dd493d499b81c604224adc39f208d12d60d9869f096a49fc99248f1a63a4c9a470c8e106260c5c4cd48e194ca0c444e0489388ca100423146ed8c4a04c43768652910b090c19082629107343c92a93588e831cfc3a04851924e0dec488484586ce240a420c6870d0a159c12b94ef013e069241dc5d909164ac241ac1d90c170ce413540918122182a0fbc05d03ed039e41a802503b2039c1e38bdb04c920d601281d901ce0c841354831820a05da416c49126550d9e1b38887062a23aa411c1d904d50d9e18983171109039e07383668e4b16a42d291f486cf009405c802525020d9a371c1af0352221a1b3c2e1004a1c94411836718c5164e47b89190522233a1b3cc3105b60764408867106ce12dc2298d892026164c29a86e28b27224432088fe86cf20441b385930a6a22440c0891890530c84185482385c2296a40fc1b309691c9639280e781ce16da408ca7112051c96170802501720094073881125020b6c618881f10a20ccc0ec85a90e49207e47f8ae511ad1c9634b93490e492046012928105c2240405c8893294624e2406c29111011f7607584108eff457c8c683951c0d181e3d8863f0c0d164e0d7895b052223948268890880700fc03e433391be47e447240e785c2039a0a7c3332569039e01280b901cd04b634b83e31f35039e073852d014e00940a7812d08a6100c18782db06420ce42c9877f10d6217c43d886f16f21244441477f86ce1a640d78a5925c61ce42f687df11c239cc4744593920221e444989390302246a201c14f01ce04b422987dd0a8e08bc01282630b12519c0e482db08064bec4188823108220444068d2d0f662112201c58928ce163433f8409055202dc08482c486cf237c48188f70f66221a096c14f0fba151c073822f0a5a029c012836704c611842c6812d0b264bec187858d0cf219c416d82b1067230b425d83ed0806069c3bf886b105221e23bfc2db103e20a447c89030d1a1dfa414c69914b202445f0481f9202224c49c88d9121e24ac24488f08b2753f4404436786ce0d961b4836507810d9e2a38366825b20d44168829108204b440643678b12519c04d81c90ce24bec154949d031612ea0a7c7dd0a8e039c012846508c6053c187858d05620ce4a71859306ce4bec416882918aa20322c9c83910764bea1b3c843101e528c413414f8fba039c2318465045e0094131859306ce053a2c9c58928ce07242a389d525f5053e2c4946701360724231858d0a8e164c08581950236527415492fb107620b44118829103e2104408880d018a0f8c1a2814ea4fb1a6434a88fe927720f4148882690a330c449d8ae511fe221c46f8851120547e614888c68fbb009405c87dc9ec70e0403847dd8a5a08bc17087dc9eb319e4338927c8fbb1f746184ae594e20a44a51889081cf009405c80e694e3236c148893691bb09bc25f40e78ce212dc0734883a5c629642f6873d11ba29c444148f185b63d644738939021a0c5c3f7873d0dd62ec4599813311e23d8c495495b96ba24ea3eeca5b004a0b6c940893b0dc623fc4728891126e256c82646e385221a5444388df120606a4086941f148609bc3f287dd0dc61c7c3938125293e4d64077829d15ca23aa49dc8cb11ae220446388db127641362f6831725c5404e465888111a2190446d4d899b122342631cc63125d362647c82911245296e52d8934986321dc435829110c92f863068a4311c717ac47140e785c2039a4a8cc312385166e1f1891087a7157c92c40e781ce08bc11482330a3200941e9854712a2162433f858d29b6535ca6c80b7016a166c40481bb07164bec00e8be129c60424572c321058925460128519046608bc1e985470b1a039c11483870b3702dc05a8c03077e48144048b5d06ca4bec2cd825d05620afc61684031282404c79f459b8b12098ca64825687a714642a692230b36039c117823309d60f2c012820b12a2300c9a683d315ca0fa443b4c6391aa0a4447e4a5ba3f22402073ca5b18c6039a5f0c67f29b2007c00e8be125f6101c0a44c63804a082c28c8233045e151c2c680b70cfe536c2ce94d9045241341df920507fe10bc97d81c9003e53ec1c58c631b121bdca0a92e19af20e647d7504d804a163405a867f29b65364601838b003e4bec20392e081cf0b8407343d784c60d6c04d818b2939039e52d8025037602d405b867f29b2146434386850b36153426c81170c1e11341c083d701cd408e2f692e294b708cc52d5013a046))))) (q (q (q (ReplayFast.packedGroup 6 0x1c042018b1d2a3e1f6c10592d7169d2a1603284eb0942128c3c8c41d0b860fcc3bc874706de00a403e47758a0613ac26884a1094632c45d48afd1a2e515401e84411a0210742e1836f0edb4b2c1f94769812e0274904471b894a12842af83ac875f023c1d740e181c22da438d8c8d00760e7c1ce839115fe34d468e8cb50a3a0194a2a84411a0a107c1fa87790e8e0dbc27f8bad04622d1238dc0e116d21da457f83a3073234d465a8d1d0a02147438d8013071a1104682876d01c22da4280871b00a22eb40258b2b094a127c3be87750e021dac1f5859d0aa2082ca8f8d388e37128424f92050e3610542158a8516551da60708b69008a1da45958d1d0e36134427585010a0a34d45d6839700721e4465a471b9a7212942509205077e10542158cd11a0a157c1d6871b07e91da60708b69008a00cc3b49421240a2ecc69a84d109d62eb41cb8cb51a3a1e4603294550882341403f87790edb0fd420d8d2a80ff1bf40e9820b00fd1da60708b690ed21db43c84a859a5634140aa83f514f32dcc24a47919a72129424f8b028ed31054250849f0f2e34ac0aa849487eb128425180d907e918463a6879081c32c9c64680e12b1634d2070c0e119a212942508d390abe0eb43a687b92a56309a070c769150a0ed40708d1d094a127c69c8b27191a4c4c69a859f15161194354958d072e16cc57f951b1969038669c8d2b164e32340278aa1262634d42cf80ef0cd212940bf81870cc603849aa933912ce1aaca5f8a9081c332ac08480e108f2184433686790b6626ac53c849115252a8625b8c77097219b46558760950b34745538b27191a0efc3b48d39009e129425093131a6a167c5508a8526aa271caac4aa19a722c9c64693131a6a167c55384a10946563c93c8aa0ab1f2c9c64693131a6a013cac68aff2b1e0e0403e558f872e32d2553cd39164e3234250849f1a3a4c4c69a859f0b6e2a9a53ec3df14f930f635784b68ed32c9c646842f1a0a105469c84a5093e0efc595876916070fac2d28c268ed312843b487710ee61c045818c3d0576494c5d652798d5e49e2593cb272b1a2bfa593c39d1a6a0e4465a8233164d56361d1839f1a6a3234ac5d3131a3956262e582a0ab0f157c1d946e589fe1b92abec06f2af9561619d865cab07151429f84e8ab0319c41ef557f8d5e163425d818f07bd55f6294838aaaf717ec22753c185fe4f02ab9d573050955e626d84d30aa550ae27e942aa75704c49d59358935f0dec4d745cd8b9e1734344557788323e82abac41d1f9955ce0638254aae34b5428e843f00de4892ab7c227010555b611492fc820703f40819306aad703ec0809306aad31aa493845f58bea17cc2744b9f8bd618323c0c6af0b750d5e08785eb0d320d5c39c86e10f021f7c5cf93fd08421822a49c10f2925559e3508654aacb13049c280acaac717dc2275561980637b4aafc04b2871557626d84e3082200741c550879b5642f41d09086aab732dc2a65559878e0ef42699557a40a0f22aaac6b31965554e1ca908eaaa3227c1488898aa9f4e8c14485990a415536a0c8027260e018c144428b838e0a2a79cc6951e71552e85584251da93fc67f89086863b138418e554989ba10faa89d5132112431c2148edaaa8f0e1c034c38d00d24822aa2c3971b45550e33c866d0b691f3634a83e90f995506316953d117954fe8fd9074aa7b0ce432e49d583662752a9dc6790cda16e2a9cc5450a7e4a22389c27926fe1d9438955378a82151c94455358d5616f2a99c6a90b7549ce9398078aa6314742a8552f8452058aa96c2192a3d54ae2af9440aa5347ac1cd919493030c4c4c0552782aa05647665323a6463952a92c32b2565548e7c08f79072e3dd2a90c98313da0c544f249a386262712470c8e113452c1e27e8b06948b00cc522550189fe54029eac5f927a94d0e2c39342881317e4204551f89f2452a9a2c529268934be2568d2ea6b701949ad551d88a2118a972c01725c9406e28c85010aa1360e80d8d828103006400f8080aa3701945f2551987220e7488b55178cf219fc2289515832a11e2a64c4930f2a1d12a4ecd9908c527760518471029125fe4ed897f0622277274ece9d29923a8a74ec41d08523a72978c03b007a3a6a572d49d15ca4bc2a89d5131dc2108c7675513884e10948474d839ef242b41088fea8a47148c1014d6b9ad6360aa88c5190a061542a87cdb1043a3e0aa86c9cb1f1a274a9f0c42306dd27c64f883e507d227ba7afc1af27c12f2e04a8bca9b1b07240e282629ad73d7c6c68d6aaa173efc3f58f6ca4e749cc0e7550985d2541e16982c4aa0b13f4866550389e647d2a80c4f709e23f82a7fc4f309f213fc8bb54fd8a460812a7dd0cd08523b7aa77c42d195536ee2e185c51b755366a6c8d591abe10746b454d9a9b210a420f8e10a9b337a42108ddea993107c7e852a18b3e36c27f8d0c108523b626c1cff11b5e360c6b64ff19fe24a847a94ff1843a083c7f8549da5e2108421490849b0708741088d82a92f1f0ca22c5c30bc542667d08e9908423eaa840d099210642046d05099a13242041c88da2a13342646d3508187320e7c8404fed9b563fb41078f7ca82b5054a1dcda7215a0e848415415a82a0e741d18da0a82b36bc1cf908aa7ef0b5c17453d9a7b236bc6d183931b414f669fb839b074242029bccdab1efa) (ReplayFast.packedGroup 6 0x10c379804301c219a61cc8a8b0cd205fc0c3866310292a2e21384211516329a54cc453094224524b6c76b0f2a114c48f8043001e03842508d230eee2a64543896d151333f422086f3073232b2543c04301c20fd46984a7980ee1bca4e3c41508c9247e3b58043001e0384250849f08aa115c54b861b0eed1e5624f8793894224a23c8c37726262b0c5a7839908822d0a3bbcd230846109c63f942516bd1dae25084a3123d1d663e3854d0a3a0f7a379c66902fe061c331922a8d7f16343e3450d996e13a2222c015138d0eb628d85f909d102be54385d91511010e28680af0086038427783ad088a10ac67d83a315f62bdc5f38b9c888b02bc1d6800f06ee11121d6c3a3001e038435f8415084e0ddc1d646bf81c213bc021859f0c8e1dd43cb87990f7a1f5c93340af8d7e14340708043073a167c2778c7b07ea191c6388ad518ce0e8c0578ada8d7f14340708043073a003c1cb83a318c2329c57083f515920dda286c0e100860e7463a859f001e129424f83a315e60ddc20a8d0d0eea1e4c3b583ea875f013c21792048087010c1d7839d072e0e8c6308aa115b5125602480ba875f010c24a839d1626319c1d7875d0e020e8c56d839718c201fc3794495873a0384021850d0d7e2c4c1cb8c61092a0e8c56d449598f6128424f80af18e21db43be87770e021e5424a815902aa310c59f82c30de71e445bf40af80ca1104a2b940d09ba0ed405784128d7f0e7463d842708322cfc63883970746318456d8d3309ba515a299c04126e11436021839d18e911161d18af6875b5094561404381c2128424f8d170a66010c5948d27075a10c42158b631a02055453c876c875b003c28640438a66345c00780e10096010c3ac87790eda340421592048087349c1df8ccf009614cc68b80e109de003c25284a1075a132c1cb83a3240a32c457e8431085601945b18d0115ba1df43b987010fa211140218ba88c23012c9024533801e1054286c37707462bf2205c6ab096d02be00b807c80ff0194021c0430a19003e07084d1015e14040078d31072e0e8c6588afd1a2e515c68085051752140469884eb1a4e170c250849f08321db43be87770ee61c043ca87d1092611143258b63057e316a007c501001e34442828501001e2e8c26a84eb094a128c03f83bf164a348c01a83f50c8e33f492986f70dfe1bec35b86cf0f321eec3ba857b084e131c5af80ab1a6600241be8cac80ff332c38d874d0f72348c323921e801f14142758397074601fc20583f5198e170c1b184a10946157c38d875d0eb21afc380877907f6003c00186f30a6649845ce440b8a0a1344205861115ce1c6c3a687b924812b9e5738cc328ae324a56ac55f0e36482c2b94611997a1c6c3a687b91be1135e38d86110ee901fe1d18397077e135c03f4ac98856326a03fc4d10a0a102c26a84eb06e20dd403f440b95922e145cb9457172501fe2cf840b16060ed403f85c515aa51545458aff19ea1f7461a4ad595de1f7456a4b03870e3d54579844115dd102e58a8c79194d01fe03f8af315de1104205407f80ca51545458aff164233d401a92e900fe2d543e191f695ff191c2cf844117362c72545ccfb0882343226bc3bf07460e5c28284d909ae13ac26884a10946170c1ba83f516462e7457b8ca7006a01947aa807f07721de4545802695f710542e1876d0efa1dcc38087d107ea1114686843116b5111601c8444954f131c2b94a8b81a60fea542c01d02110f561ea843e8f231e345ff40af815e03821d7c4a509420eba3bac4a1093e2a423b6c4a10946170c1f940af89d6134425084a3015e1db41cf839d07222bec6888cad00ca5154220879119f91db605784d10942128c63f83970746318456d8c7500ca51542208c710b86020c03e820b005201040218b3f16fe10841f98b6d03a911165a581d4815f1db464380af18c20e6463a8adb088a1bfc3b784a5093e2a141f54445990e140c5bf844524a62c4a222cc870a062dfc55c84d909ae135424e803f0fb62cfc63d83f518e210b40728cab25b205a40b2844501324e821fac4a10946170c20c83f516e60fca1fac4a1093e191c20c8492815f1db42818b7f0eea31c40578b3f08420fd465c877c815f1db43ba8c71190e140c5bf84eb015e2b6c0178aa716262a2c0378bbf041e49bc2e184a109461dcc1f9841918f52a9e01785c30942128c92986f70dfe1dcc36783fb001602aa545c02f0b8613ac0238a8b26d502be643850316fe0194057840316252a8603284029517136426b84a109461d343b9871b07f6319c069809d004d02be02085c30942128c01a92530dee1bfc3b986cf07e60fec20a800b01a648fc05747758eda321c2818b7f0eea31d2542c5a517fd1dd626a84eb09a2128424f8d3308822cfca2a838d274600e456d801d177e4b64107841503a631ec37f86470f32124a3b6c50309d60e7c1c88775150a2bcc64f8b97142e00f43b68cf515160dbc549c4231a192a2e03284d909ae1d0c3a5874d0e021c6c66187db16aa010407283b9004d2a1628184d50942127c5428ac915c200f43b68aef1a662b0c214923b0e8e1e5c5488af68edb1284251876c950b140c5428a8b17091db620e85c30eda1fb2545ca8b28bd2a4632384929517108c6534a858a061344a2a8441150a2e4c545842319f52a2e01e84d128aa110403287ed0e96)) (q (ReplayFast.packedGroup 6 0x2cf40b781531916195c324899283db2ff40f186870cea0d341a481ed051a0a3c0f385b914a11db627c8b8b2a3d07b63ae8b11069e0d2c5ed8c65190a07b43b5cb7d2a3e00d467141ed990a1d74588871b04b231043b581ed18551dae1a5834d288e0aec6378c8b148a2cf20f6c76b0e360964620834f06962f6c6328c850abe0d840f181bf0cfa19d41a68c8b0cae1714324925903b207b44f1476b990a13d4645475d97fa078c38d825b16fa0834642834f06962f6c632855f168e2e8238dc71b286e0d2c7fa471b97fa2f8c376871b18820afc38d8c41190a0af45be92ab03e51c6e1a7834b140a0d24503867d0cea0c3c1898657141d1bce15f81f28ddb078c1378be28d9b06bc43a46bf8b0e5312331d5271c52055c72541c18382023435a46518d9a03da2ebcb51094e12b44868ce08a1b12ac256844689bf13f45b2944489470364210849d8b860fe223ec47d1dea1074776447d8852107c87841f583ea08fa23bcc9103a5111e28e8386828b051422343ad8882117a161c651269e2962091c3b5275d03860a38639061102be0c784ba808712449d4882c8053064425d400f8052048c25b800f005202bc091847d0cde0b0c23b80e1094a0eb4482400f805202bc091847d0cde0b0c23b800f240a004c25c818d089e010c1c542c385864f2223ec4a50946241c23bc12316de02ba223c141004d0eb65498c748247127c252812312150dae20385f929b5010e01480430a3a34420c1c3bb08e9048e09180af075a101c1fe836b0052003c0c18447240a0ed400c859107b1111e63a8391193d060e05783b5075a0dfc09180af080e0ff41b5800f0306481400c85910c624eba0c1c18307ba0eb41bf8123088e02bc1b58029001e127455e8c75073e2bcc23b847d09be08cc2a944df8d52152c34480810c6111f624f854d0aa230541738c6288ef1634119833c875b128c24f8920824702bc1da8123015d0e16a9a85f725ed0da69a883528587063425c41878d4a12da057c7950052003c25284a1094602bc25b84b90ce21aac357818d0306153428e957b14f9060e01480431a2102be014818f097101d635492268053127c01480af0f2500a61b480af005201d420a812323f205fe1ec83db0cf24dca091c47508ee19e49d640758052105405783690086003c07084a50946127c53f885510ae0b0c54785d9151a17dc379807508ea11dc31881950a3a114203ac0e1001e010c251849f094a02bc53f802905862a3c2ec8a8d082a1bcc4b2836907da101c03a83770f22109c545839915ed01d6252849f265a297c42b885500ea26a499b86352b06243203ac49101e6060c0bf81870cc60c54376815d00ea048a161c0af00520da4021800f01c218b423a84150c5a1bcca3886150ca900a60578369094a128c24f8029102a0b0c53f8a77151e0ff45ac42c38586205401480af06d2003c24f83ad08aa0e121d6c85b10ba2a7423e862d07590e161b480af102a51c41c29209032e11da1c2c815015e51c41b48cae805302bc014879483bb290c910949e8053003c1b480af0586010c07084a5093e137c42a8a7710ae11541fe8965151a29e42eb89ef08ee11d40ca8145028219dc3188451070a147401381dd19fa2e8c014876d16da074a26fc3690586137c90483d9032e110423b44df86d20b0c33c84df07fa11d226fc679001e0da405782c3093e216c42e83ad8b22101c23a42c38946127c057892080eb0e7c03a807718ce2cfc621871b05861d745bf870124c102be057876b06d22dac28680af86d2010c00780e108a6115c4a986bf12121ddc48f80af12b2137c2a684db075a4f4a4acc0e108ae254c007804306d2114c35f89090eee247c05784a526aa1abc25d818b276a11ec23b863507da11041d68969135a2a5407984910f2231ec1c88ca6923f48241ec818f06fe12ec357854c92130384007804306d2114c22b895312121dda057c4a5094202ba484c7c70a3216742c7855301ce301c61084f515aa191c60d46bfa8121ddc0c7891f12121afc9044909894a1284484447d87b24824220837f032e11f4318c6310c6a13a24a9c453153212945b7890490b31634904466989fa106432594448a1b128c252890686d3128c2528815076a241c40a83b5001e0384252866912a625642298457123e29ec54a83690846106421386470f22321a1b4c669094a20541da895908ae21642298a7b12a60eec00780e1093a2afc2868cfb06d21abc9e9495992a619a440a83b50776003c07084a5093a127c42a8a8d08aa185453b8959157e0da467d850d883a108463d931316b50da61b4850c92b3129424f8815076a19a4546845514ee254c30a885507760da400780e1093a108c20c84270f222ae4638850d88de101c28649538cd220541da8043001e038469189530de6129422b877714f519a640a83b50086003c07084a50cd2348c4a9877712c22a1c544495380860ff45438cfc8de7129424f877714ed19a640a8669093e0ed4252890a8cd320541da83bb06d212942298905075b003c02180e10bb20eb433486f2923f1a94423c62d0ca90eb6252849d12d6211ca0486a50c5a0eb40c88b5d0d112056021800f01c21294250817f0ed6247c3ca87f912da2a6440a896312e6256456185d912ea0b6c4a9902312570c3c32e4815894220544954ac38aaa154c28e957e902b) (q (ReplayFast.packedGroup 6 0x2baa5b5c00f19c92da60078cde96cb003c5c64b19801e2c625b1c00f19d52d7e0078cba96b7003c66b4b59801e33ba5aac00f19312d4e0078cda96a30d9413680af260d2d0e1a29002927700d4958481d89ba5392391ccf717a50c363468e7285e71a6452142f189ee15ca165c93b015d0a2e9318b430f4509a6692880e826f17b40868347094204dc0c490030e4609d4168412b9b1a205a057c81d015e0a2c5aa883c815f02bc5a8881d0396071c0e4941924ba0a0c409867f0afe19e441e80bd032e04ac18682e10d36205c41381b3104a208424f826905960ce44218f65066e203a165c3450396071c0e490cf20760b2c7fe4269861e09a45a942cb85e20bcc16482cb25092d560e381c924b92d4640e81c7039249745a8828b10792d4626c84e1041607140e385511b0502be0578838851702bc40e828b16a220e25a9c827104a0c444074b5187ce20aa5a7c48f26412d364b984608b33116425b428b819e16641454b4b831e5222057c81d283219c40e481c7015e0a0a3bbc77713252d1e19c8d8c84d307140e480b904d12d16a4f93fb1a6d2d0e08686e10e420494a4f80ef27e92cfe22093a293f72e7c4fd94928c6f0d9431986372b05172e6dd8dc50b96384259ec487092212345554b2b8cc6401a594ce5f224e055477e4b27835a06ac47e4b258356209a329c48f0ca52c8e4d692cc934724644d188a294c7298c43b4b2184ba4f0258fc74d17951a463489314963b4c4425846098bda182258ad109083a44ba545c62503662a2a57cc4a515f12c4e35185b893ab1a7c4ea4b1183623e3a581c0e707b12bfe29c83e925052bf618a930295f712bc2314af98b0e2be24cec0b9133916c634e82910b612bde0d5813302b92bce0cd868895df13fca094ae9a92e1ef2573d4c707220e748c84ae1837a00d4047936c95b706f427c855f27f2493256cc4ff15d12b4e195835a959300bc27c8b8b03a52b1e28b847682233d6c106811083ef145c0fb4ac39d5e45bc7a2841f23b12afe0538962957b0c54a0b4ab9a3ae45a420e91e6953316341ec43e1819e0f82549c5eb27fa27ec3044a8f836a0cb40b94a8da4064eca545c31310752a269ac93cf27d92a1e16e855488df1a242378a7e94fb29f49d14a7f8b9a1042152c2a505ad29f6220843694f7455c8e484291e5929e679a841f238129de24781ad256d299e08693dc94cb528c43e4a6390c20a4c43549a3852623da4cec33702ed25f64e989cb12fa528c4ec497792ee268c4ce831714cd268e18889a294bf17dc9cb4a5da9fe54047d484ed1f4d262e52e85a9131529768ad85a522ed2946455893505262402524d1fb2979291e3dd84c0948b054c05649db919e0a3447b496d89c625b24d6d29f11ae0a3447f49a98d4616ea4c9c58f01cd2636135809b04c525fe12d8b2e84830bb45318240896706b424184b292eb1a8c81049738bfe52da4b6c247248525a626e84d50a99259690595868e1315ec38492c092c704c418a815e92c316341c083de8b9322b4149890287e309bc66941eb817205d2093c127186607ac15a8b5283d707ac6268d0b024e30cca248cf30cfa19d40c8819901de055c20d81731a36196421a8b4c83d7049c1588c32824f049c5ca82c1024e2e544b08c4d03c606fc33e834b0cea06440cc834d069e2d4c06b8d0b02e6055c2e48beb17b6325c6608d150cb62c7c1b0808f0c9a00cc1f88997132607ac36345c983c60d2c1a78c1305da09bc4c64127824e25840e693f4824f258c01780ef1a16064433a85bd12c231342e48beb05da078c33e834b069e0d2468d86590c96292452e8a6512ae09bc34f812692c7342c0c886750b7a258462685c917d60bb433e834b1a3619642e287cb09fa192c37e8a650f861cc42f1848d063517264b08c4d03c60d2c1a78bdb1982345460984f9041a074437d87bb0b92342a1f8c08f07e1258615f8b53057a2e5468d87db0dfa1f0c68a85c523ee342a4acc4231e39254e64b81f283df1c640df85c501ae1eb435a81ef15c524862718410923f12ac9c0490b89ba13542a94909817253ca483c3171ec921761fe940a90b71abc2dc485783b2221242ac32119391bc61a2810d0de120b60f18ac704262dd240ac693026612245d342f986224ca409882f88f2b085c3064127824e06bc9cd479381ba56223c8c4f303a10d5e0d783568eef152c2db476ba21644141cb910287a30f942c183d089e313dc27884fb23e91c6e8e4841d23711bce26d84d30a990a2e0e4828a8ddb0d3c357858f0d1107ae0f586b483db078c1a5834f17fa1c6c0f68be30dda1dac588809318561bcc3bb8ad904261e4412f8c4105da08bc4ed46f38ed6024c6158b1117fa07b43768be30e3632141a586870cea0d3c63e85b50b42291c1768c4104be1bca3bbc7770f231c6c0f682630ed61bca3bbc7770ed6024c6158b1117fa07b43768be30e360d2c1a7825f0462310417689da8eef1dac0498c2b16222ff40f686ed17c61c6c64281e30cfa0d2c33a834f041a2df412f8c4105da322c32b864914911dae0f6871b014e1d76569826483db1ddc3ae8b11069e0d2c5ed8c650e3632140f68c4104b21daa0f6c77703da1d7438d830f04d60b04187834b032206641a7834902de07644bf477783da1d74588871b190a2ff40f1867d0cea06440cc834f041a2df412c82c11882) (ReplayFast.packedGroup 6 0x35c06c84d917f10f4e98f8011059a085434883d3094e12b44868b8e87a700442528415018200d40aa878d0dfe2aec367936087534c7c25384ad121a33c20d0c1a1045e004498f867b0ce6129c2568655121a33c46068ced0c8e28ca10bc895111a120444741a1857a20241d482b307a6129c25584630cf6066c18486730cb2064c16081730d02068416b8a3b0eaa004434284a7095212b430089410b661c3c470815727d6085a387c4a5082a317c6248c5d09de167c5bf86f518be508c61442178cf619cc32c84a711c2055c10b864b1589085e4c48997134e085ca4543d38ce60ea41608809094a068434084350c3a51cc9fb43a985820af415984e51026180430d850d0336064c0b983a91a3e1c3c5dd8c29188a311c62e81bf0b8a0d7c28b84f50c8e0f4a387c64b198a0d845e78c371a3232840df85c509ea157c28b92588753129420a83a928f61c3c40784f50c8e17943e987bb0e3a2fb2409c68103420acc16b880905d1203e33d819b0612129c2548c5d187628dc5f9470f8cf6066c18484a7095230fc62f8ac50e1e2bc2404c67303260af41ad480580262a12348c4a7095a243458d44a58ce619ec32a84a5100a1a44a3e4805894e12a459e880508fe12144e048058952129c59e89bf091626ea348c4a5094e12a434889b113651a4625384a9091e122454b44a592e21a4415e82b11012201425286010296347c5cc8c37084e13f401c80d70b8a31aa404c69105620af419688050296347c5ab8b99186e109c27e803901ae03e455d86d304161c6417482c715c5201615f86918326066c2548175017213943488789145e12045134789891611fc51c46918336064c0ba80b90d22129c25584a9146228d41f78a288d231a440c9819b02e6514466c469189ca064c0cd817328a2129c34887891896203c40288091539203e25384a9155620263258d06900b129c24289328f13139434884a70f12245a3ffc6470c9631723c4c6910f12129c25484ad090a31a23c4c4a7095612a45518aab07de2a72348c6910eef11fc240891c8d2312a4329c915091624b2272c67b0ce6196226ccb1718211296554861b16ad10ce0828a8e85f310e454f8432859b13bc2798bae859706bc4e69023021a079429694b1273109ee4aa893d062624fa134c03f263108ee0d78699290d08e69a28cbe83df1464280852107164f543ff416b84ba05ac04241c98b8a13d432485610bc61f4490c87190481069e11792ba82bb13ec2118647290a1fb2011cb470046082c0958c2b1086205c5798321066e09a4412880f0e7a06ac3758a1b014e09ec4b140238256008c0e48842804705740958c2d101e09ec011812b102e2bcc1958321143606ac1658825014e1634599885b0dce20e43d0869082bb204c095830f015e20140d3883d0d1e205c57983370642203c134882503561ce439e87350e6e189409887210dd61c9c3ea82f905ee08e411d82cd0ae209ec962904d02ba00cca3182e505b61b1c41f8809104207bc9f3427b8046123c13d42cd8c4a008c095830f0ca62af413dc83909122dbc41b41a7902e008c2c6812b061e2bcc19b832104d2203c412885b14361cf40988839014e1bac91741878d324c3a040c4890f11008e01183510599008e6198817004620ac252883d010204ac190880f1086209c34980af0b0e209413d8c2b0eee1362011c82b0102008c41784d902560c3c0c394090ff2202422c8453034e209c41f88330d32206a26cc3e31071008e252883d082a1a8c26c802309ca006490283c1108e0ef2252c08107ca20aa1aad4530e9a484a166caf3102d02060408c33101d020605780810b3a1614620882b104a205c5a388430d1e30d4165827b826202bc06284a502560c3c0e581c7164a209c1aa873d0e6a2ec4388941d021609ec2f382cd05ae20825a3cb47102d310640b83210255020640b8c33010204ac41c8c3518820ce44214c41904e203c095830f1ec930d61a88af2986704ac616c337102d0206040883c83930ce440b4081838a071c0e4808110264a1c615c813015e205c1468af2839307243bbc77710b5072610581c5039240cc7bc94f5215d2f0e0368bc2984f051c31c832125f1308635394e8983702942b68252982b19b433c86370b65304e06680268f1304cc95f878927d9302e9a283dd2af9301ea1381d097ff03641fc4bfd9c2e45b41cf91c697e3138428f851d00e2009a5f5c77b0f7d2f8e7d18d7900623f5c5f88fba97b3114c2de818d27910d961b293b692db0d944b6463186ca18c20a2c36502892f4e1b2954c82070d940814bbf86ca54da5d9c3652a7117d61b285f4975b0d94ab54ba986ca560a2c8c3650b212e9e1b28c2c974b0d9492b4ba386ca49425cec36524ed2e6e1b292c8972f0d949d04b9586ca4bea5c9c36524852e361b292a682730d9409c4b8586ca4a22089c3650225045e1b28116804f0d9401344e986ca13a25bfc64709812d2601c85c52855282606b85c514112bce095832b104d297e5ec8d7c92c3066457945b18b0a16c240ac31710290dae26e836a8dcb00f4372481da53e55422f9c5f3103916663558598903f115452f469f8d3e207a416cba51059256606689608f9700d43e546cd89f625620d9c1b30d991bb625386ec870b115c1c24b2181362c82007c00f16912df60078c0a96e7003c6364aeb801e)))) (q (q (ReplayFast.packedGroup 6 0x15924c8c4291321311610c82131eb917f697e85fc98871a543064c4189f613fc92a8fe4987f0ac415f80ec98773c7c1ca8d668b672d742d94c378a3a55ea61ac0ff004d30ce1cc8e1685ff15ac17f472385c2523a134c723294a52ac7d9424f807e059c1344085810a026c191824e985b4d4ca5d42ff85fe0942615c5cd25b130a61dc9208840f019c103491f8036247a611c2b105ad305e02792069823163c13680af069e1aa42fa850c981b4e549fe4bf983760ba416a81a497e72fcc7d284271f552fce21284291fbd2eee5dd91f297db109440b4b6d902e10a48ee491f80262db22fdc91f0bf613a25e9c88b11ee245ca51891c8eef109c73c46538eee194a318c1b110d505f6318817c979f51e41e04bc38852109c8b44bbb8852109c8b94baf9af23f541d08fa2973b03b45a84b99a9f252625a3cb47173237241c88dc697330e641cf91028ed71daca8c9129072644424bcc97901f12e5e08b8c169127224ca8e4b8d971a37545cb8dcc971b2e3488b839922512e365c68b97872e0e8c6e44b8fa25237345c6c39b22212e260c79376970302141424b778256065c0c78bad02dd1a86350865696db00745e9468991fa0f8c47a4173832e063c0b94673a91a19cc6b883a31f4d19ce1ce839f1af901ae04d93a7013619cc0b4806b0d112d5e10d82191ba92d1e8888dcd072a4412599c04526e12c961d18dd6963f2db451d4b1b8072137a071c0e3004d2c5e323864d20fd2c2e02f94ac8ebf1d7c8574af5a3962bce8e685a121552bc65c2865495db42bc7bc90ab1c9e547c0aa8ae995521bfa562c14508f12af605a83c7014a099255dc63108e92abe337867f0b712ab601c84f9249a1bec3dd8aad20b251dc8284aad89f21c7432391a52032237485543559f8a3ee47e08f691f9611a41aa4aab803a100a554c033257a1b3c9b24aa3a89a073a54fc0d712812a76326864b23a92a3e46a828d11f90bf613282fd04d52a16a6688be88f719f423d4a7f804a0a2442d948e9497114c417475588aa114433786770cfe1a0c2dc8754947713f48a44a3982aa13e49ed4a37a84e51122b9c6f50ae528cea8f8a31a4d22dfa514c4f909fa3d421fcc4cb0ab20fe423383bc929f00d44a789b0944f1694a194a1b8a9628662cc890c9373045c22549b38b4a2dfa4d8c035149917de2fb94da935f42ec32390c0934f25c42744997804a16e24b8c5890b712556a3181c10d8d25060198cd5015915a62b483bc88e711cc4b0493d8c9a1302384c5610e11223e7e48fc50c9a3e422cdc59b12650d5627a864706a9210e318847a907f13d43238ae916fd0c0e1818256907b157c1b084f50b86496c927470f8aa655e4387834b04ad104e99684128f5f0d2c31b850c8eaf170c56e44cf9f0a3ddc7c18f531efe3dec0df849d89ea157c1b084690b861ebc26787570ef21272328c0330ca2293241cc83714320c8415e9340906f0ac4159826a8287050c09f80269067163419e482f897212dc0c6941090570e1c1b59478904f4bbc1e2418387fa060a125c24b02864d741434825839a203c10c821b1c45139624884e4904301ac03381a4903705940d24817902e206c79e84231e21206e20b84191e31205e62a8f4a90271a5c521922914cd203e7c290cb043a36ca13fc27f2789202627c81d0802300445e14269802209a2237c01108dd1ffe0088a7e8afb00442be47558022556a04cc0110131173600885cc8e1f004465b46918022292a344c01117391a160088b968d0300449ce467b80224a6a339c011248d149e00885268baf004495145b380222e320bcc01102f1037e00880de8a1b004434441a580220692272c68d299d136614688f8895b00445e1838a8957169406044a98016000c055414d81aa053407c44a580c608ac99d43a9a4d2493a1c7cb1f0ded0be630d956c802300442eb419b845233a20c9c0b9291d030610c8ac8802303040f283a918ae0ea406084a50326066c1b8956d171200420cdc4a501820ea425584ad071e10e417c8c3909aa55b48ff41938326066c15f85b28337066c25444a78a3e15420c9c4a503260afc1d4843906e20dcc15884a7018210545ab803909b255b40088d1f186e0f4c3ec87011682075457a820b25d513660c9819b85ca129415f83a908720dcc33980c08327064c0cd84e50a1a19ec077815702e6136233dc3a916ae129408383a9018230e46408011045219ce33d8cdc8a1b0ea462744a9894e07341d484a5095612a49ef82c4894f129c33944d9895612b44d789b8894f143406084d9094e12941b982210752079462b867b87324bac57a4673875233722d9c7ff158914361d48b9889b30ea4252836d08720b045cc44a7875212945c082c108711036a3f83bc8753030425284a7095612a41d482270a16018c61c846325ca10dc20984dd05ba081a1d4c0c103ca0ea4008840d073603040f2840d072e2bb2060c50d09b203041d48af507323372286cbef01811366060850d0752328224ed587001612721e9c4fd29290ea625384ab0c36118a166c1d10dfa1bec3e187bb0343178c26587b681831d540d083a9002219ec33984a709524c7c0608655059a0f4c67685a10c8e29045578aad0172120c4e243d3894e12b448642cd894e12b46068c230b3e191c40040c180220b342528415095612a41e98b771616084406081551576) (ReplayFast.packedGroup 6 0x22a2789c64b09bd3c462478938982703246094eafa552474a3add3450eb6541a74ecf9f200a083c6ee488b91ee247418b888a9d1713f4a25924c9cbf456c8de841d23a52d365a682e88227044c16b4e4b9e8e33b60a98e8a957333b472f8e4a93ff4f8c4ff49f393e62ae2725d5771f5533b67ef95751f492c5658a913e93e727cc2118e4a93e733b48b74985930a27ca4dbd3910fba26da739c537250527068dd91cf083a45624ddc9c1090a26ea4eec0e913b9397e21184171fa117ee33b867f0d0617ea725c41922c1261e24889869c73240c24788869c2b00ec0188d56970b2e1432b4df58022069425680c9004d37ce35192c30b711c2e38584c09ae7130493488089447005c5114c8b9ae6322c6b84d7387220e7c6b9491591162454244891c85e3108c32382f0977f2efc936446f888611ba6adc3911ab537c6456889f062622726c1d07f20fa191c83c41198232360a6e4c07712ad36ee2af80c09b1b0e446fa4d8b8ac22e2a3f6cd6108523862178c2f10fd932e60118cb8851706c41454a65913e229c53288ac9b0703347b14d39913e21f418b88ac988f008c6238b9498df50dc6378b609a6b22d44ea88be8a5719dc29540fd81fa059400880269a6306b442f42f1a48a0bc2695c59924092e2e27c8b8b2499349e28092fc9a47163c66f4053816e014a2efccbf0bbd31862809424946313e451881d292bf157c564406980d2111a41fc419107d255e13d8c6112be0c444ab4a3f8a7228fa68fc6af204130b62348c2c9a3b0f7c066933a9a3735e41cd8fae9a33041421c4c358a02129a2f2c0152409177e9c9844e81bf037ca6f44c38bca130c2ef4107820e30d268bd2032726558a68ac489125129b6280953094c316441ec447f967a122c23f4a5782ae38e24ccca61133229b418a8a5686d30c5c1b44d1182aa2aa2686c4291f9529864cc831706222982685c321294d200674e909887cf200449983e712212d262138b489967167c8624bed8b3e3b7a5b6d0a9196642f24f5d10d221e191c884481796da205c2138bec93d327ac4f44cdba646430a194c26504d60ca45ed4bc1a05a2f0466d492192420ef2659c59f217d1ab63568cb29a0f0f6c1ec93d1031e067442049eb8a7627ac53949e993d627a25e0d02d178210948f84d05a24e39e40a98f2e951b2a349e84d019d0a054c79f49e591062792413c4db09a6209a67ec64d02b2559267dc32b04d532c62b593c11962095262dcc5b20e933de76a8427216133d61cb909a8c3b19dc336861c99e333c45ed4cf38c9249aa678c0e128f132d61908cb504c932de65b826499df065c1434ced882e47624dbc63328da0c124d0c4f327b526664cc89b706262682674cce9115533ae49b828f11b533a649a828f11b133962c883de99c32e6c1444cdfa79a2e924f5c5390a6a27aa66dd179084e45c265dc18d184525f6a6e897c985b1fac907945297d30cac174482b804a30b235cc4dd105501ae35c806a974700bc5f447af8d521eba377c68d0ddd2e5e10c8cda863b0c745cb414d806605325c9c4f90e39182634c860895271a645494365a8320d924b6c4d312d9207e0118ba28c6b008c5c946338c6632ea125c1ad24e9060e31a8182818f031c1254115822a207a313c02309d104de3138136808706a40214ae186c22b8257cc34715f1337634a93ee99b700bc9394cd98d3a538266bc315275533568b4916f084e3c4a668d077217e41a486081c92069333e4ed88a2996f32dc135482789c6209a665cad922ad331e10c8dfe998b42ac70082191f8919863308e148bfb17f42a94cc384ca0bec12b4bed88362fb48b342fb84ca0bec1354cc19ba641e410f913a85871a341614bf1803a4b52526c51b0a3a1194231811708a210045f849e7949a4e14927498986422f6a383c0570a221c1a4c0c9812a420c5c18889e6930326244c08982997b0a9c1824cbb85520c1a1b4c1ab06d132e6a718b9486d31a4c1b44cb7864232d65ed83c499630c041624caf822e11325d9c12b17664bca622cc451b5a3fbc1078f7e96db47745b69301102d32b608b844100e1329e10c8fda99430c3c16545fb8bf61432291c58f0a4531166228d8b041a35ea64fc1111fd932767c9945f220d326e7b8945f20e1326610f821b1af11d6e216875a992f3de4a2f9082942b0c5450a410181f604040134c93872e37d2648cdd1226a0e8c89242238446492a646d1251ba20e648894c8b87323e72293c1e50406078c2934c87a68a1474a6a838c95b70d8456d4239847225ca51ac485146928061cd8d7488f7066423d4985a7e226124fccc8721851236246848b13110d5e500894b13da27d41ab89f8990f36b41cd909695cf531c5739147072e45aa5ddcfe91b4126fe2128bba88ff11fc4df4c8582260ba2640c3a31ae531fe1cb83991af931f68c58c7d233a0e8c6f94c7d872e0e647104c7ba5c23f0a63cce25083a383a63ac3991b6131c696a8387002611549024c339866464a637c56b0a1931b61d08db098d73dc483d821d1b3d319e08d85ff0549319608380ff03fe009a630c27b128d317e6b6839f1ee531766d890af0732426a62dd07b072e41ca62bcf811eea0e4c7b94c5589f25412627cdab07324252127c10d289e4f9a03dc03f00f6093a626c19d0af20a22625d3c32449093e3d4824e989310ac5dc4c47880e)) (q (ReplayFast.packedGroup 6 0x43b291ac22d18e2080237cd0ff21da0e5c1ce90dd1666436a29ed51f0eda1be4263853ca0ab15842af9054a4571a9c351858094ef189418a8a769d57167c4af49439286498a400d4d91002083c755521ba6aa523a8cfc03528b6452a286c035005e3502140d3c1050214325d4d43f270a1c7230ecba90c394646595887ea21705dc333887e887b10f4943506b84564eca58ec1e5276525e62e280d712f123c670384291ab916c60d88b1c85230a4447885b097c313f4885498583da2b6402d41f58a2e07d2246c48d13092f665f08bef26391d8620b833e8cef0ff45ec85bd0cee1d827b7c5d9128652a271fc27d00d5332e53d8cca9b0f0b84041450f8a1e361c8c84d9d916a22c446182cb10c5340622c82e893db41ac6ce821d1edd16b675885ad1b45279671f8d41043a3952206ceb1081a36ba4c1c98313ca27b2659c64709861bd490f4c6da9f64232516cc6d211928ae51585351459199e33393e51a01199e7808e6302aa44ca07ac66701e91a8630e86a08ccb16a465942ef8cca0bba8c6d18d07460e5c6f7518da32e0e6470d4c93a31a0e8c649518da33e0e6471150039c0e474c1cd918c9fd348ac91a4fe39b4e3eee1cd909094fb29f421c4f89818e009a78dc4bf236d3c462d082989c8316a4a694b178c962c5c8664e09a18a192486341f584de01740fa450f8a1e145c81244cd89ea13b486544c5899a13142bd4a498ac24c924efc8470ad2195221ece090879258627c93312a3d1496524953e81430e1c2908525014118ee27c89de86073fd47dd40a1814225842b58302828b051431d4d8595b2379a64cd41b22ed3106620929c947f071c037802693ef17ec22844f189e227dc8bc84f522ed27de27684ef22f518c690d863093df0e5478d49e1a2ee11c61d18de6881b39047c48a3e81d313eca4240a381d2028c238840c936b400c4da4661a6f2326433049df8d7e3f8427a8fe28d7f13cc27784ed1fc918ce4ef89f713c21afc4f746318c6613a224dc155093506ce0d9863091fb06cc47e48e38bda238a076c19d01da304a6b8cf11126133060d488748c6b18d466042498492098a5c2c665058514ae32b852b17092eee5dd8fe91ae208346c25283a09202347364ff59fea5282200c021080232ba0fcc1f9276549de012948f069e14325f9cbf31d3149d60d7886e994f429486384692171081e98b820705092de66e681531a892a2e45988bf116a231454588c2937b22f445f84811189034604b80d0930f22e443f88b1118a230c3d98862927f2de449f448d891a261c4fe49b5994e386a446c4851119198e4de89b5090a271231ac6350cc5280e8c38e010736472a383c2130e0d0b3632482cc93af322c4eb43e187c2280a670c02319c132b627e8ba295ff1a6c57f496d804625b2140c567050131c616d8082949b00bc0158e4481c7072c07144e189c22932303c68d0c0d2a0e0098cac8e0f168438349bb8a3a31c224ec41909390b3627a82cc88ff2a0c23f89baa4e702e4a6f4a578ce2503a512ca25118118d669e821f0c6a295c7324aa3806a2a8a682cd7b1b02108c6b84b2996523412698c1b11a610a0614094ca94a31074a2245fb8cde17ea422c5d914a10d9e422836711e60c4444a526f8a6a472a933c42723a52d2e1ec8b4b07b517468a183a31bb116462e880eb0b212c1e58390a6a45748ac21384191e55496e76c90c1084e42ea67bccf721553ebe1ee93451f5d164660985912411241648c83e51209495e84e83991b654946858864b2155491e1d190a294070f641ed80671405490e6a98edd07363b42920d241006600e472252419d3600d47184b2996a22ca291fc5c9126d48d691591bb08423cba917d0b31db61084863522b9e6a470420d91cea4273cfc8f3842123ad483e6d98dad083236a2905d5291c313ece0fd8ba4922f55f41ee8fb28ca7194c48b5207974a08228fcd0b1215610648534b89896e2e2425c51dda386472420c91b8a327054c73d5147802e501a804d147059e40228c5cc1307bd0f0e20183c2a2d739e47e2893b20b1459e2f6810d28b14586841913f95b23de289ac245050544be8828ad91f21332e6658fc29853009c6098c28a22f0b9404151118b8a442ea2581d0a2074274aa98db2a1e300bc03c50999f3a2c1284ac42315b141fe74a945f1d9d41f611484a699d733ac45650738d564ce2757ceaf1e5b3cb41ce839f1c4541a67c794f69f3b4b9c7ce504daa9e032c0678388a0770b8c59150339e1e3cc41d08d5c9f3b3e74abe84d1274940b611a8f8f176d3fce7c28ff3041e36ca803c453277103f60b480fc9c9708bc2aa4e09842608346ba4d0797b6341a5cec40517392d460ab81591c612cc670c841d1c1124a66318a5b18620a2c1994825904a3f8c5988d808c6b05540ac8f04891b12344c244058c6a1014141cb510505245e49489169983330469e8b2b043e392a494c933090a24a2801c21f043635ea7fecf9d26893fd610f821b1ae13fbe5bc8a589fdb06dc9684fd1806200ec6a84fbb9ee6422c10e8da09f1f3e3c9a24fb3a74648d45824faf87b60f6406694fc9f4f25dc1b385c89f3b4b9cabe86352a920a0a7c7c2db16093dde0fc8234973b0a0c0cb819d17393d960cb818f02dd3d8ea4d8f79215a08746d34f5b96a20a1a7a9cf7f218608746d64f2d9bd20e8c8bc4f1d87d2) (q (ReplayFast.packedGroup 6 0x497a10ec2bd058238b46ab825305663b8c2e2836d043a0e8467f8f05273e0e546818ef8843b1d0c3a587190da212a4151414d829a3a6c0168d74840f1f14388871f17ad071e1058ad31926082c59b8edb043a3b7412f8ea5038e147c97e84a70c26186c2d98edf04a6496c3238207086a2472103c20b0c361aa428f81c717ba0b742c782070bae17342b5861c84bf324c1058bb925761054a9e899d04a618d4947825f1dbe3ad476681c905663b2a31ac2bd1db63b34595864b00ee251a10ecedb00e614b410e8e9517720acc15e84151d963b3412985c50c9613bc2f187d70d9e33047148635015933065dc84151926082c9478edf197b072475a4c938a0a140474a821d1db932067d7890c98ff13d44f34c478d5249c45ee421d84160874569c0831aa52afea4084d128ad2a0e0ec8980908b268c422923e89931bdc37e86b70f860df426491f694bf1924261401f8036007a3fec3630ff9027e0d1809e89cf13dc9274401802e10020bec4e702f926ee28089ba94031abc91348fd80c648d233bc4530ced04fe09f8cbc836723f425781b2903706b466040bb808e02ec3aac16900b6206a225c755089503f602380fc88df11bc615401f803e2a0a2c8c4fd2221072e0e5859082fb13740be48398b1a311a034c51d00d120a60a38639105120ae24786b39a1e220c3d082370dce2afc13246a7835206ac43545fb9926400a2faca5f0bea31fc64045f594023eb22cac59504a6106c74145958832109c71943c38832357a1c1c5fb0bea118a1bfcabd15650d6e6b2839d1ab1053601780391ab9035606a8cc902990d661ac859501920f6428e932686b316541ec8383185e0f0a064c59507b214741ee80c906b21c8c41543598b2a0f6428e85b681931654904818f07b214741ee80c901060d6c2db85290a3a020c6b58b2305c62c8c5698ce916461acc1ac88a71e3a2c8c16c889b05162182064c595241203241ec83830a3a14a41ee84db29ee07642018ab286b7165490480c9031e065c1ec837f0a3a28a42db8b231072097c959835b05c61a9c2318ceb19224cac326864923cd20e6591832b1646136c1ad866d107120ae4158ff894534ecc29493d084a7094c79a42258a060892129c2531a2a3c62129cf451e6a28a45f78d690a02094c30d854d0a3a0e647904a299e6a3d3c1cb8f211a262ccc6b442fb8416020a111c4f70445094e6c18d691dc2348471e802b1ea2167467e8ea3043228a4a9686f70dfe1bec38c86cf0e2a0a6413680c127d212a405584cb0ab23b24043825704a60bac17d82a3015133f67a58d211ea238f42ce8cfd243934866fe8dc51d4634846248f449a4354ec9368f4b1a423ca46e28ea31ea23cf423a8469125a22f4326825f1e1137f66e28ea30b6e140c7a88d211e523b846c18d690b3a3c6411784f7249e4a3c3dc8ec924321d341ca8bcb1e422cd41e5957d1d6534861df8d209b8b360c6b48ee1043228a401781d30df61eec7a8859d1b8a493c7944dc59b8a0efc78c4dc59b0635a41cf8f349a43348478c4d139a263d3a6c1cbef0b6d34a63dc87c10e9a1c0490a81d49a433cd468ac39f073a35a45f78f4e9a270e8c79a4d1188ae558a67cc58d0d2116ee33a86870b7517e60bb919082fb17e40be4ca5965221fa5e2c197031e05c25a8c30f16a22cee0bb887e9673041421893a7013a0f0258bc2bf26e928f608b89f6930b123c68a47fd838651ba3c4c3a11bf9196622293a68917360c58b8e0880b700a402d43e7883a2b6202dc0a707ce07b451e82c100b6122c61290951831122e15f848b1a520b0405383e7147a07b44c28415083a049c67c846508ba110430d878889170d241a787fd07ce07b451e80a70582016c33a867d0cb2318c408848b15b128f61608a358416020c41643e780521ff41a78349146a2c8c1df8c250cfa1a1c0d186750caa307c60492091832191c1f34a3580520b94093843108c900a633a80288ffb1a1c33a85b88f1332941c98d2088f71e2451a8a3c85030afc218808326d210c41bb84d50106451c020810900fa01849b881b708f64ba41728461050211423fac0b929e111ee09e8d130cf60efc23d42818cde4ce204fc09f05011be682693d08daf13ec2f146c9806a510ca8f46c38fea1ff235ac5c3167111f6053826a865f0cbc1744225844a129a1c8c229186903de2e180d90dae1f0ca2280f70bc21a344fd42f9805a087426f42f585ea0a8a078cc71167502a687680a921fe03c405486f881e30e8c6e240a997de3714876929b011e4c4c87b408fa1da344420a808f1b8a508486d847d21ee2f141c890dc811f43b494d90fb1dea41bc870836105f23fdc02b92871f16083c6888415007206f4aaf8e5d011e055405486c70d921ad436180f121e141be17c8ff7250e3e2c10783bf22013446688906ea20339748808a3921f5344617c8ff7250e3e2c1068d1115b2436a688cef517de4a1c7c590ed1b8a344487091010abe12aa688c2f91fee4a1c7c5820d077e3974880951f0dfe0efc72e8d1121f54a1602094ee85f30be46e2808305f2089c6e242f985f24a1487f529d84da0a6217cd29d21b6140417c90f6a53b4a74115c22b01054a766e2839f21d94a6e1cf90da9a07140c117851d1a054a1e876928721fe08bc5f38dc5073e436c1cc90dd21ee4a2630d92dea50f2f9c6e292858746) (ReplayFast.packedGroup 6 0x333c093801d25b630f40a481bb1be9023e028851d0a0608bc2a8407181721d72028c22f00e207a4038822f0a06014494782bd05660b042aa9511044a186c1428b2319a210545dc8ff080e308bc2818051251a02d40248be7057a0acc0e280710c36242c2a992fd172a146c089885b05d2186c9bd818f09c101c6028822f0a064a3494782b3057a54ec1838df317ce1bc405c807106ba3232038cdd11b7a386470b821d1b2d01461e48503045e2f9c15e82b317721974418808f031606540a2937b0a5e0af40c58be7028a4dec0cb819500a208bc0e282dd0c36184c646836702861ebc2918070828b06640cb819500a2140c11781c5186a15542a8951100e2175c0a18144811f0af41e48bb9106219740288503045e0acc160808f034e30d40b185552a2212f4a9a818f051218d20d3cd2b187a1abc3fc84bb1a0206342fe408f857a0f245f3807f05660b040d3859d0d8e023c6e991150732449a047cbb9082a1bd40aa8aa90f7e023c5bf8dd722560e6488c46f59cc639a47338c49107e3982363c1a7057a0f245dc88310cba140c11786c706ce1bc617194e70fd11b1e15e82b32a760c22047ca9f011d18de32484c10dea130a0d3c2bd07922ee4418865d034e08bc0b1855505c618da333c4f5196518de5f382bd191a18dc470898112ee255c03b83e91bfd18de15e82b305820c1412186359646122c59588948c3b246c445891311ee404c437417d877605f427445cd8c6e0c222d9c61b180515ce324916e8a631bc43f38a428a5f17f417444c5a426109c20d91d8894f33545e1842523cd068632484f5034108f627d80d70b8a08f223dc0d3004d0d766e48a8286b7054c5fd42418c963d2203fc2c117ce01fc6b381c31e9a0e8c799423fa066364c81983a306b5070e160807f1e86340c5f7807f0582070a111c61b1c95070e7998f1f0732359a070c0e1073e27ba070cd5b1ab901fe03f836d01c20f2203fc07f0582038471a82c100fe038471782531c5238dc71885a5107e3124719407f8446038416082530386192427a82bd00fe10542f187d70fa61b3c3dd823f0982169459580ac847f2ca4056407f97720b0411f8f171e1e0e5c785807f0746356211fc2c1047e2fbc6ac8d031e160e64787423f81c20b0412981c30c920af432e81770cce2252111c0e10582094c0e1864909ea0acc26585c50b8638ac776857b0f7e1b3c3a4822319fe3b942828eef08560ddc6aa8ef102b248ca111c2c104a60acc2e2841504462ee4772422389960b0412984f50386192415980e10b8a38ac2bd87bf0e921b347784221845e4e2a10ec64909ea158438e87b924321c6411140e181c20b0412981c30c920af432e821d04b608fc110855f1da616dc1208f228443087411f825b057a197416082530386192415982210b8a3b2c2db8eeb0483169452042218582094c27a81c30c9215ec3de87c3043a08fc15e865d04b6213c42685e324b217741108531178108fe11792908443069c2db8a410a5e168c76e421d81c20b0412981c30566087420a8bb90441088e2e282408443192427a822104461c241768ee508463bc2111cf0d08463c92110cec308463aea10ec2bd0cba0384160825303861924159821d0442088c11f84c11d6e3ba477587b924321d3459a87eb17963a9c13683cd268a3b9a11fc6490b8a07240f0855f1d79088e1608253038619240ec822f0b6e2902110c21d0b4a3afc0e48eea81c30274160825305660efc0708ef11dca108c1ae823e81c30af432e83bf04460b0412981c30c92088440b80e1178208bc94889b708f6108c7978bef073e358a23dcebb05da23ca070c2210582094c2e282bd0cba0efc0e18649056614b42538f151e1e167c26087b924321c640708ebb0ac20902070c25b0ada25fc5b08a4101c2347c23d44a785820884129842307422f9c6b14221857a19741df8223013a0b0412981c30c9228bc0e4822104b63aec1ce8ebe8447027416082530386192427a82b3082a0efc11f835d0b8a07242f187d10fa61eec26084c50af6167c2638ebf1e5e088c787435d9dca0e74775423f8582094c15982211de63bc47728eeb045e4a445f78ecb1d6e35542d2856100620bc2110c2c104a6070c32484f50b8a07242f187d10fa61eec26084c50af6131c1108f471d8a3c5c111c15d04b6000c55a4221845e4a4475a85a51d7d087665e8eca83c313d42b985e28387070c15e82c103c23bec5f3825305663b8c2e283bf1dee38540ae8f0283c30b0415e81c304a613d42af821d03b2078412d8ecd1d72025477e85a50aee1ee490c874d047e2f2c13783cd1d523ff477c421d85820af45f38d570386012410e92bb252a3bdc1d08f04843b0af4160822f1e0a0e8c77e41c397ce0b0415e81c31dee087475c8d570eba3b3495d81a704423c143838ea883870af41608e2d043a3ae42b08d570056094c1598ee30b8a070c27a835d0742518c1118f050d8e167411785030f5a14242a8425f873e3bf210ec2c104a60af41598ee31aae0874716802b1d9a097c77d8f030c8e19740bb8bdb0b8a13d477e85a511e62254260893702621ef4ab4938d0f8635c449992ff0bc5097e27a89e70b4a3bf210ec2c1057a094c1598ee31c5a355c175821d04be3bda151c915112a121c496425f8b8a13d45dc84151e06191c2f187d10fae1c6436782a30016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c1a5819103320d3c1a4826f140a281c62c831102ea21fa01bc237028a19f433a81c900b6099c01b82bb0cae024c5fd8c25043a2fda049c14503c60d2c1a7834904de281c5028a0f062605e201bc145046e072402d826703da078c1a5834f146a07841378a05006e024c58782ed161900de1a5834f03c609bc5028349140e13dc01b8143034e2dec1898ba883c307b45ba81431611072611b814503da06440cc800504c607cc053816f10fe069c0e2c35b166d069e0f1834b069e0d2413783f1140e281490c83110dee1b945bd417982f2314a0a2c2bf028a00140be81f3014e0d2c1a7826517b606863c581f282fb1a1c33a834f069216e4a474179869e0d2411794ba828b0afc59b81ed000a2dd44cf8c18828713fc9f440f980b600140f940e9a28e0422061cc1307b502860bc8f071c7605647a4408f82aa387203fd05d23521d7c8e68c2d237d01461a285ed02a101262db88a8800f016428b821328b900160248be7057a01440478005000e37a47118e071bb238945dc859f082a197403f8d4f0b6e387c32689c50172290203fc07f05662a7c054400780fe0acc00280a901ae023c0288049005a001c8e9915f23aa2ee420a80f90daa1eec05089411cfd02861df90b12a5646aa003c07f005a0acc00280a901ae023c0288049057a0e8c8bc914323ea2ee420a80f90daa1eec8658725098219348f8400580a201fc15980a109de0014003802d01d22ee420a81430c92030c4bc83a321c631248724143857a03a45dc841500fe001c0168005014213bc02882b30286191c4bc83a3219d050e15e800701420e8c89340e980922f9c15e937500fe001c0168005014213bc04780510566192407490d312f2109c8ac40e981420e8c003cbe7011e0284277800501d20af46e38ddd0b3e0acc03f804900a236dc2e280d70c920f241e08de3013a109c8fb897903921f443e9800712b61eec12d8aa7156903a60028be7057a03a432386491ba503a65dc8415000a02842778be7057a0acc0748db51b9a17142cf81c481d32ee420a80050142050c62480e8828713bc5f382b30b96178c3e987bb00922f9c26094b30b3e369a074c4ef17ce0acc6de8dff0b8a167c2f187d30f764922002cbe7057a00140748dd70c963872074c00501420af41d1912b153a4732002c0a1011e2f9c002847122b9001605084ef00a201245f3807f057a0acc5dc84150cba050c0748dc31bae366c2e289790bc6197c0024143977210542778be700fe0acc2db80e91b8638146d889790b5200cc520825b1a9903a6277802d12f20e8c87540a1811e01440248be700fe0af415980a123a245dc87e91411c422ee406b802d082a197407c86d30daa1c64365936705da41945228e8f077e096c0f0864b11890286047804917ce0af415984f5014237946e08e031baa2ee42e28649082a178c3e987bb1b5e169492440a18092023c03f80a1082a109c5dc9170814301fc01684f5011e014402482bd056602844bc864700e1028601684f521ae434432480c321de3124879408f80a201245f3807f056603a491d874b0db61e740478dc1073e43a2047c2b300fe03a4028923b0e961b6c3ce8be7011e028403f80e924761d143dd87470f8610a40d040a180920db405040e980920db45f38eae80a301245f380511d5e03a416082b3057a01fc5f3804900a2050c0be80a709e210a491d87470e8a1f0c3dd814521a2068487e4145a4761d1c3e1874b0db61d0c38c842901ae17149a39367028a508c4c886d722821a340d4864714862dc44b140e985660af403f8be700a2050c0d3839d1b9a381c6dc8e050c9210a491d85c501d1069e02883a1028505f60be839d07422de20becd4b073e464c8944145885208f2028c04900fe0af45dc8415028a0144024807f057a0acc1df817d03c2055c8a190d1228214940d3912083c3430c87c91f1236247bc03885a50b8a157c0f0417da252055c8e54145977201fc15e82c1028a05f4183912b02ae4732183c415009201fc15e82b3060e446c89390cf225a14940d3c55f034d0c1e2768157239e439c85585a1060d05f61df8b28828b0af45f382c1028a0efc1d18d3c82f305e40ab81531d1905e67338155227905160bc817d17ce0af40a283a31b9505162cf84ed02fa2ee420a807f0566055c86f8145060f19242e281c58bc6291c3e9417d857a2ee420a8be700fe0acc0a281790b3e157c1d181c502ae19240be8dbe838b374c6da81a78c8e05f62e281e082f30af45f3807f02f2055c5924179874638720a2c2bd00922f9c03f83a30ba2055c70f4143828601fc0ab8be71bc601fc0ab804922e2055c1d1915882870124050cbe7057a4dd2047c3a11b8501c689d91f10c9247ba028c05102ae0554732405199da44ea024c049057a023c117850300a214742a98bb30c261aa41718d03056607140a180711a320d9c1a58c150b9a1ebc3188179182234bc65c80a080e3140c28e8553176607140a292d500e2004c1e29295251e02e43188366828b140c03a8552809301240a1cbb9045e140c028851d0aa6023c3548d03058207144d3851d024e10d42e783ff1a5e0e1a038c51d25aa111c00d801d0bee05f4490404987920b0415e80511a064e7c11785030a3a154c16e9203011e1aa417182b3038a0124947928d016a41dc038922724ba18c418e92d5088e) (ReplayFast.packedGroup 6 0x134c27584d1271e18f4010809f144646245098b61088a1da403d83491eb612ec102818d034611442d6409f813e225c0e381a31602203c2138f52813f273c0e381a3160234fc4f2880f1ea60ac40aa897913d9008616d84d10a020dc428285b708e2008432e833916ba0dd49c7809f10fe06841fd828501e20b944fc92432646055451584271cb106869c784d10a020dd42828b5d0cba0ce41b885b708e2008404f92f50d4a195442381a1228e0d2498482e500fa2ccc9ad84611ca10686268850106e214142db847100424e3c1ba8b5d0cba0ce404f86a5108e068411a820905ca00741a4847a813f288c8c48f5b0412100c11a40218cba0ce4352865516ba4bd4423938f16420bfc1f893c1013e00841448349044e0b9423dc87f13f2490c991846b145511c632e83390a0216dc18785050372160416d82e51b3911be48f807c88d748bc20d8427217106861fd85010cba141419c8425268a068444b44458046288c8c48c29071510967c7823488430afc32e43fb8d4a1954317865d0a0a0dc426984d1271e3e741fd8445067209521fdcf9d07e318bc19c8cb1259e006c1ee838a87b725942604029805233e203dc02900f5037e01480de81fb00a407e435f805211ba1aec0291be90d6e0148c2a869f00a45fc434d805220821a5c02909590d2601487fe864f00a42be40998052026218ec0290d210c1e0148684860b00a434042ed805219ea09cc0290271069601481a4858b4f241fe9514857716dc354922705761a2415ec61b096d0aee2db854b113e020c43580770c3637fa159c0050879099e0418c02802300a40b2810102d20042130d127223e44f47ca8a2720f1097e23f8deb167a2a6c2478a9684a30a74077819e847b123c0d68d0f2516258a0c8c425032108ae78e88a6842b55cc6704211835e4e220f9c0290bad07b62f681e32452310a0f1c1a927fd03d63e6853507d203d20e2c01503890786a4f829d033d07261938126834f1e84373879f0e4e069c4b141c5804244d20e1cfb306c9070629a8942821f043c57c41a7a67e4d620d1c20b010606860028d6a833f001416241998b1a4f4468e41799e0e068474b819f1e0a3bf40d181791df6157c1158d5709563b320bcc1991dee0efc0bc41a39d523b340d08e97041a066477b81791dfa3c1c0d08e97077e289c77d4179833e3c14716817903423a5c78381a32a5a3b320d1c6ff0d9e3c1c77e92ad1d72068474b925f001200d46718efb095248cc37d87bb0dfa1f0c36286f70ee6066477b819f1e0a14040d180791e020e640d48ef90a3a4bbc2df81a70026481420a842b1e06094c77f85db16fe0fdc34a8818834f067c782942f286210ec77f83f707f6121c78141a383423a5c10c8ecc833f3bf40cf81991dee068c77e41a18342070c78241a19dfa06840cc8ef703470e5c5998ef883433b340d08ea9042a14b42db8f070b420124a7b88c083434bb40cfc3a31aad06660cc8f05073a3bf20ccc25f02f10646211825282fb50a4460417997de355a0bac5c508f60a820afc58d00d22a62099c4890c4604cc0d5873d0dd61ccc57b815f266a11ac06c8650828b393c8558145215d05be21590a8828b191c27e925326661bf426587c319ee178a09ac5c3084203644c7412784860c140cb86c281f307ec14140f7997e3e3c63340bfaa8a369a049d42509aa34ca02dc8e9204624e201bc6a70dc624fa014c02900b60d241a78687012619d42dc8c31069a0ccc0868005006e078c0f2867d0346318c05f823500e62ccc32a83df1022243431040bf8d0e19d42dc8127006e067c34185010c36153428e904681270d241a7805b0d0e19d42dc8b2280b700146128b7500b62cdc01c81e309fa024c60e821103aa1bf43e180bf181e51245fb85c501ee17842138c1881ef18040938037017e303c0f18093183a07941a6834905d208d455f8ade817f078c5ba8093183a084402d8b370072075437f92bd0dee1dcc2e1842109be2ffc91c84891831024e5ba805b166e13f401c81e30a5a024c51d86f70dfa1c0c3b987c3017e2fdca248c0f0b86036421084df0d6a0fdc918868d01ee07740fb40bf96ea016c59b809314761bf43e186ff257a1bdc3b987190e06078c0938b8315a2015c29684fd00722adc06b85c5268e03e4607842109be1ff45ff942d24721ad4918868d026a03dc0d48531017e0b3a07cc1e3024e2e0c568805716ea016c59b809314761bdc01b850109fa00e41a5834f0856557c9028b0900262b84a188c0518022f6c1af81c117bd024e5f7882c80b72dd451a809300b6049c01b81e303ca0d341a482e9050208d2049c2b517ee18046128591183e191c60c405b806e4c4c093403780b607b401b839d1811016e0498005069e0d2c07c8bdb0692016ca47826b057e068207cc0050cfa19d4341834900b6099493b405b806e14b42dd4037828a00dc0be80f90286029c02d89528287001413540f982fa024c00282608127029c07c4037806e05140f6834b032206641a78bfb17be2f6c6028093286e094460f8b090ab213dc0a1816f038a21fa0a1c34b06920b0451a8b75233e258418b8a148127024c02d82c104d5024e002847d03e500de0028093006e08dc0a281e3069606440cc834f069207cc053816f04c221fc0e2826f140a281c1888c58812700dc11b814500b600141308c1f00b6)) (q (ReplayFast.packedGroup 6 0x216408b819702e630fc6094443810e0d7c1b9834926260f1c221844b877200a2221c6af0d6219c4336866f00462efc2a3854b0a82110c2398ac50a5e085c5fa844a88e7015400d801d08e609940e1852288e723145428b51117e22d43238fe7096a2e5c7e544438d5e1ac4336866f0a8e150496a95710036148c1328a8516a222fc7c688b486bf152c25083492abe151c9028013002a16e42a5858d17ca0f1c2b2951708c10d262a3854b0a82008c215955f240a2efc00a80170a620d2410a83c710721182043d3130a8e152c2a08023010e10acaaf9205002e2efc2988349042a16244c994d71cae3b7c866906d02aa109c54f43498a8e152c2a080230d5e0f1c22d825f0776101c274421586be0d6c1a48843088611ca043d3130466021c2a3854b0a82082c0118bbf042a02ac2ca857c842b3b7c85b802d042915f67248e3b1d2634fc2518e808157008c1df82f715761abc29780ab042d14be4c2892d090624ca294d355015702e44de4087a626151c2a0820b005614bc2b4808701b205544a0408784160854053859d04a63a8427e93e922963b1c37f86fb0d9e1c540558299010e09b429445698832106c1294531a6aa119210ac2151dbe43342518f828a5f4c4c7e78f3b02aa4a0405644a394761bfc95e86f70ee6137c2518489247100a6500953b0a5e10ac014452f8a8e152c2a08a012a762abc01183c7076e13a42e982ab00464da41b9846312b2009a294d53b155e0f1c291cc1b25de15b466185d289ef3ea41ca8d7e89e31abc17b44ef96721962270c54b0a8e55b226bcc33238d13161df8c0288974d542258462895b4d6c2014167804600fc91e81670f520bb45558026894f317c7bc44a18d5e119224fc4fb27c1125e1db8a60815f008c5ca405184da02bc5cd400f801e01420a8c00f02a1121e00786068903003c5a1447f801e50720c4c00f031111f600786c088f7003c3354471801e1fea219c00f0f690cee00787b0866b01849df42d18ba633820f0cf791daa2c1c858415799aa129c0c88f3e824b218c0d8812502ae1e8c25881e1118a0cd443f8483117a18b461041e1896217b491b824b090222e443f88bd027a10ca0abc1250bda043434b86e10e421f7c9ee82d10f2a0b8444b4125821a1a5c0d888b508f6231423e833b0dc21f7c0f08211024a290c43f815707463f9a19dc8b508f6231439c87a324f61a7c23886a3132d078608686e10e420494077833b03c111f60868f6b260a16c418787a301de11f223dc5ed036248dca5188b910fe041423d88bd09023dac982830f0f4611f639081e088f7528c43f81b10bda48dc45c813d08fa11e4647847b07da22ec606930488fb043434b81b10c7222cc1898fe71ff60e8c811447ba94621fc09e8479191e0fb445d8a9327fa192c3a0878488e312bc460948f144a2c745cc446b9cf6168473e445188821182206c1b719550d76036801d008e05940b4835c87f719dc337866d058905c609e81b702e10fd6030805f0ea90f0e1058ad8801f2d645b18b6907ea0f0c5b987750f2e1d1c19f923b16ca0b0400743c387862c645b483f516c62d641df84d716bd0fd65b18b590c8e13d41e18b190846109c5b98b53001e4c4c5b583bf16be2b542d08b7c87872d645b183f516b62da432383fb16e60f0c5b28c4916a50f0e1e1800f084e055457487da87872d4c32383fb16e60fd45ad842f0786024c5aa43c387ea2d6c32383fb16e62d4c98983c316d60e6c57543f587ea2da21e1c4a1093e4a140a584970786494a1fdc4a1093e1b3421194c887871c043cd43758432074a197c55f079a15dc3dc87c10e9a1c0490a81d285ff076413142f9999e152c2c942f7932616e215ec6b1244d0a1e29681a284ab001411a4201800a182a05fc4f917550086100953d017e105401081b90d4a12ec0c7865504aa2e1ca128a7f0429095612a8b5d0d4a12ec0c780bf082a00841ef85e513bd095605f84150042509435284bb031e0804a9e80bf082a06e41e3865d0caa2c84aaf9543040a0856917846b1dae10641294205804a0a1ca474201817e105401086a5108e2d743c78348834307f410a40bfaa7a02fc2cc88b8817f001435284bb031e12dc10282ff06ea54f40108023271e06e431e865d108e19545ae8af1064a18ac12a81a1291e0af45119189077e30bc19785290402082c15f83c305ee0fec05f8edd1f02432c58d90b4817f02fc1cb82f887f705347bc9465213d0be68498f75213a0be476842f7a1920bdc6d843c388560d22197c235065d0af60dc820505fe54f4352802100462bc425d818f0cba1954192862b04aa0684a478629108e0dd49c783c710fe0f0c2b48ce516662c1415e43c3803630bc15e8529040227e410582bf07864c8c9218155072e393215ec2350819095612a8b21014a0f1a102c2050d4a0af41fd44219daa42c455690ae87f715541ba953d0372197418780051b390f0e5768ed486eb0f0c16e802106ea54f40dc82db0b020fc6041840c878700841ba82db150d0dd601186a505fe197497a8af10976147c65d42ff96ba26a217bcedf216e3e0c17c90cc811f359c0478d4c850b04c417b42058d4a071e5ae85b88343165c14340f1a572094c1e18d62813f21fc0d588b480f71314909825308323cda010c42108e2197419c85010d4a19543178b5d25ea211c282837506e2) (q (ReplayFast.packedGroup 6 0x2dfc922849e837f03b4069822f046635ec1cf8fc481db034c1058ad901da006c069854b03c2544a076c0ed0416034c57786fb0f761bfc3a4801b0466152c2ce81bf15b22dfc3b081e1082a440c22890b8837f034c2a581bf218e07861058ad9082a09620dfc01b045e167410580d315de1bec3dd80ed09ce31042a3854b0a82008c56c924b098215dc20a86490ab2119423082bf09d2280481f8b15223e101ca3c40ed81a6151c2a58541041606fc07690c51e9247cc4c9815107ce476a076c20b01a62bbc37f8749007a127c0764151804610b4072815108c903b60df80d30a8e152c2a0820b00464334129899315b2105420b846523c21abc07641bf8416034c00d89bf15b1034e2a5801b01a64234278846508c606fc1198de7086e11048a6839922b906fe00d822f01a63ea41198de7005e152c84684f122e6082c2328463082a10b421d8c4122f645940e986f70dfa1dcc3e1942d0cd2436415c910c81a7006c11782330a96082c2ce81bf09e231040f084e108ca118c20a842d0876085415b8de9201e2e8c37d87bb057e034a15bc59d059a0adc6f1910922c6402c5d186ff0ef650b415c90d4856f191c6b942158b3a3e947d5883f1f41078610a801b045e31040df8233041616741e083c9056e078437d87150f76034c12e929d1835034e26080d322ea492488442b7842a151c2a0801b07824bbc0118bbf0a9606fc278822f1f4a2fcc7d58647123a212c21b4215803608bc62081bf0466082c2ce82b70f821c0438b81e11ece085414c826f1ead085600d822f041608cc620859d056e1f0438081e11f4a3eac3238bf30f7a1f0c1e085470a82008c10a84e90b7e178a15bd24b0982412c3239044842b15641db85772afa1f0438089d703c3074c8a4802f1ab106fe00d822f0466082c8448f731b4200bc7b9859d1462423a0a8c6af0429050637e84cb0d7903b6072821481a7191c326910e815700bc93f4079a2be453c1cc8de88057421456c8f7a8053449c8969123010e3e4200dc01b0b1a4c4c2a380230056184402583bf0ed210ac42c819701da00a40ec82b7092900a6015804b0036008c1df88591826034c0af843b1532151c308842b082a16340149313046615041058473088a01e47a491f323b63f742e18b1f07ed01e62ce807902a202ac7de8fcd1fbe157c2e183f709ea2fac2bb402b83c2006e0158029262608cc2a3854b0a82008c296801b0c220efc5df841508562aec11783bf0416167403c8151037e13c45428141015655f41cc8fb08283082c03c81510b3a06fc17b86b1028106fe7e28dbb234905462ce8f7f12be42820a0c0a70b3631a4344862302823b6c7bf90b3102a13e4a6141418d260d042ce8a8501563ef47e68f5d1fbe06fc324883d1ed614542898151126102ae01784f90182074c2af85610df646d482987bb2492097413040799af638046d6801f944e37e200dd53b005208cc2a3854b0a8208bc00d8e011b5a264c27880aa803708cc01483c72a762abc01593130a8e152c2a0820b00f24b541c3843f2ae255f4009801b003e4814291845304ca2a148b540799a7e0f1ca9d820b0b3a0d7c4c984f1015639e47978fc5230e13e4060951f00b24fa49ed86f70dfe41643b986c50d9e51e40528079095203cc1fc9471237502ae1e38a85157a099497794790ada0d840a0842b01550506232847906e605040e1436195662a121afd0ab0732425a016c55f0182390c63f8fb6805700a498982330a9600b47a4802b0856119423084f10882317212cc4f108c900b601491f2805700a4862802d005208cc2a3854b041613c4ab6859d08ca118c20a843b1d1a38748ed902900560d8c2e180d900ae0fdc4aa877d20c61b6c380871716ce28ec14d913d1ed63f7412c88be805b00a498982330a8e152c0118611077e2efca9d91cd082a10ac86291f31c3a3d248d9847523b60bdc01683610732170c06c86b10d5e4664231859b18d21a2454292d52afa10ec31180b900aa40a41fb81bf0ef21aec1d5836911110d263b98756856f0adc0b940ab880e116a047c3a92291021e01c84a28053152c11993130692021c1af85470a82008c01480ab130a023c1df8aba815715042a585470692008c5df82332626021c078841b1b62383c6b380ab01b225046a6441b805208cc1a48087262603c40118bbf0a8e152c2a086471b66094c70880ab01b225046a743a79c0e191c702408f811e191c6a7815504a500a60118bbf0a9608cc9898349010e0d7c499836d0a8e1504296802901560bdc1e386b11206112c2cd83a70d3d00a61198349010e4c4c0118bbf0a960d7c6d38da90b36489c9a5892d08d200a46d2435f8d5e280425d802126aa0bdc2dc953b031636c46a98da908f2106c48a84531b66148432388511b45021e1178086842f14bc10b402987720efc01441e188960f1a043c3492626151c2a585410046021c1af8bbf0886489c0f082f72626082c250864704a6396451c8f848943008c5df83490a8e008c2dc927112e22e9c4628abd1985078601183bf01562aec0f084a10c8e24e444a852f0ff2114c481887b1ebe249a250d0b1194e0e646348f61213907860a5935503c1110e011808706be2efc1b983492626151c2a585410d5e110c1df80ab157614bc10b847303c3078432390b1194e31a20f0c59b03c111ce059802302be) (ReplayFast.packedGroup 6 0x21fc45c830f020a54220f0c9d313b2272c483887f1292078417441ef998e3f0a0f0cfe729ba272206fd4bb0b0225d401295331a3e550c04182e9000a526c4be80de837f0fa4a48419d8ff2243203cc079073e36320cad431088200741ad861508b5054e8e68649239d05462f68a67021a079c9634139951e229a091ca1927a503f6448893711fe21dc320892281a30dec3a783a480cf019c06840df93925432051cbe525aa16d2036c023172a163496a806d03dd00b65f48262803716dc001c22f005a037c001854b17b20b6c278801a805b028c01680ed857e09aa06fc0a301be0994135854b005a31840ca8993009e138407f832106ca53aa06fc54b005a000c6308c3d00462efc20a842f014614b42ce820b020a21fc46188bf118a123c12591e51d0a3f4c68491e723ae1e8c3cf876d2a3e18fc2ea87df0f0e157c2ad86f7090e1f843b985eb07e5028e170802d058206542a5899316262fbc05140d380020f6a051c54b09e2028c05c81bb016a264c01680470006151c2a080230416034c20a80df085e0efca9d8aaf195e2aec03482150582008c2ce82b50ba613a42ac8ba118f5037e160859d02a64d3415f8ad9193a15cc6b940d3800600b416080b90a8216741058c6101be034c0f083d50989034e0168047017232ac630800313e5028e01682c10a82000c2a5820b017605444c984f1014631841e080470046027426293a706ba0f540b481390719028e16080230b3a105405181e1013a131407e93a681470b04023859d085e0efc55780d302be0e1c54284d71f8637fc01780a2817748f419a93bf00be02ea016c22f056e0d2c27c800301da082c2a085470a96264c278802d05ee1a8c12f81bf058a067418783cb0b3a048c8e18f3f22921bfc37d876f0e2a0fac7b5829a82470adc1a584f90a8e1504076820b0006152c4c984f1005a0bdc351825f037e0b14a9d81230b3a14bc9ed8e35007228c4744434b8a8e1504076820b0006152c4c984f1005a0bdc351825f056e06fc7438f4323ca05549ed84fd23d90b165f78d3f058a471c5428265078e4bbc35c84d6858b2fbc011859d09f2074c37f86fb0d9e1eec2bb855909d20b141e3859d09f2074c37d8715053209b43dd924b0dfe1b3c1a58a311d1248449ed8ec10a5e21245ed434ba38641841cc86b9231d0b166b08d472422384a0dfc373155e16741df815f17de0b141c384d709f206fc927855f0f822b2438091491ac10b165f78373155e54ec011859d01a60b141ff84e90ab20d2c8f28ac91c250d2e294821682bf008c0af42b781da00b412f8373155e152c4c9800300460adc1df834b02bf48240af840118250d2e0018fd31fae3f0c076854b05ee1a8c278859b0c8e3f6215bc0031d3e391c7eb859d1fa6484436887c116fe3f6212fc02d000610e20cec26b2215054e7eb8ad922d9047674f84291fb1028e564855f235e28c48d6402d8416000c076854b09e208bc17b86a3005a028c2a38611023a22e405c83c1076a097c8b48ad91fa504762a380a30c22000c0ab40a381da152c17b86b10d4613c405188b912122f4a051c02d01da152c17b86b10d4608bc27889930a8e000c08e83c524120ddc051411d8366082c1da8653023a384c1bb83c8823b194c8e186531fa647947428f3f09f212ac9ed855d01e6054c43c8875107621ea051c0030a9603b44c98aaf005a028c08e854107aa0f1a08ec3df033a113a051c02d01da152c17b86a309e2151c2a0800302be0ed43298951071a004caab402d8a8e0d2c9028017002a004c2a580ed09e2000c2a0802d070e0adc5f7822f1a7e0bdc4c9859d041631ec26b84f903a61bec38a87bb053215dc927826d0ab206fc506835f014604740a58a1d27b62a1473b411d8a9603b427886b10376069416d811c86bf0d2c076820b0006152c27889930a8200b41c3822f17de31ec26b84f90b3a0adc69f81d30df61eec92781bf0a8e481400a85770ab20ef438a829904da0bdc35886a32a7614b4644940b0c3a2acc545434b8a8200b41c3800317de300a15bc00317de5582016c0ed0a962abc11784f10a8e150400180230416536c0168611056e13a46658a85016a02dc307955d07760f0215bc36b08120adc5428cca856f02d449083c0805b00b41b5840907922abca6d9205002a24841e3402d80461674274855906962a14132882725de2fbc9028d3f056e004c1cc838b22fa00b461940d38046536c65783b901a50d2e8e38fc30eda39da15bcd471af21db470b40ed845e000c76c90bf0b3a082c7be803901d9096627c8a3b0c8e15d210ac21723c907865f18ad922a245b46dd8de0837f468c0348bef22fa0e646fb40d38892034c226419584660546001820b0b3a42fc7be8dab005e03b68608a312175034e0ca818d033a21641a5401b918622c409288be800708cc11780d301da27442ce801b045e034c07681bf02a208542a58c41000600c40f087450f762dfc39441e186de127c20a8ab9075a3eda001c2150a961674119801b045e034c07681bf03c2264c62085470a82000a0a8c2150a961674119801b045e034c07681bf03c2264c62085470a8209641ca80039b0234145bf87b90f7e1dcc3a4836f2476000c6a8815108c635dc21d8bb484b308cc00d822f01da13da10ac59d046608bc06980ed037e07842a584f083c335b47c18f850062)))) (q (q (ReplayFast.packedGroup 6 0x1fc068851f009e0a247b2887f0bf22ca41a580a081a300b4001882300fe0b84a47804f0bf101fe00192230a02153428f802d0de625a428e851b00fe0d94011918b06da14b40819313075e112445b88af118222ec2c180c528060342081c003244614042a6851f005a1bcc4b4851d00fe0d94011918b240a20c408987f90205044e9028831121a329203fd20501fe067c41b807f01fe20c41708103a91e464203fc1a106ca03fc153819e80db471c7e182cd239101a69e88d06805b0efc016805b00060b941ad405baabe0efc025850110660d7c904806925be008c08a402d800a00b403683bf00b605bc15f81e100fe15542ce810300d642ac84f8f79215e3b542af8258820705bc280807f0aa6146c011956d00b60ac402580b502262fa203fcbef000a016c15f81e1029a05bc280956d0562040c036955f077e012c00182e10a9a1bcc4b485090a3a0c8ca9e825d173a0d6452d8811048201fc21584d686470d740d0832317010d76a47808506b310847bc41e182de140402d8103061e00b4aaf852d06b254f405c832b03c2000c16d854d0246243401b851d149603f41f288e325c623d21acc16f00b6040c002802d2abe078416d82e105ef0c3c6ce42418c8e17548d28adb1f8905beaaf8599005a0b94505955f0a02016c081804b03e62c8415f861b086a0b8c172816f0a3e14fc2028b23215105be0f982e52a761542081c05b061e00b4aaf85010a32040c80d855300462e542c78599141617cc17182dd05763e3431941038a0205ba02dc005005a01b4280805b020605be00182e50f8d040e28c812b17de557c20a8501077e406c2a9859d172a18042cc85bf1416040c31b83631f91016e02d865d17de0014016806d2abe105428083bf03c2040c1208c350aa21554284860105c605ba120c7e9048105be08182f702dd0906002802d0b3a090424590af1ae63de2120c65d005a01ac05c8d3883c307842dc86af1415078650c8554820744ac0f08f9080b71974002802d00da557c20a8501077e14b4001810301720d7450d819d024624342a689690a3a00dc52582db06b20d840cf829d06d20dcc442836704c2090402d8902848309043238f99010e44c2120c1790c9209021b9c81118620ccc34681dc86d3511c075841286c3557c00185010a9a147452580b9006e012c29680ef262603fc25b81c30d1630c440c8d8886bb1404081800317de0d841ae4363a85600bc70243618172000c32e8005005a01b4aaf8415077e142428f82e102de07844478f791f222044442836683c30b346e68261223600bca3b416f9f9242bc8958e05239a407427e8057005e192c23b826d1021040e002806d2abe10541df810306c2142428f836302de133c855909f215e078485343638a861474aaf835980061974170890d09160d621b0c0030a020d76172854c82e744ac32391268207000caaf822902560b84a478c950512284c0818172822b0454609435b8a02488c36f854c86b3292c1ac83e512f629d45588f5f15490d664b58a6b152a3d7c540402d800a00b217bc6370c9217248558667213d00b60168bef087a082c280851f25fa311c61a42b9872255b45d3953b03e500b61058bef00da14041df82b92a7a0bdc97e855525be154c1af85190a36001401180b50416012c42d8c450b36191c32587f705620974089802c85ef0014aaf860104162fbc1df86170c360d6429f927117ba327a15cd55f04160ae430d8601077e0d64aaf85990c2e0bdc2dc43598a0215441ac812285ef082c280883315090ae610585010aa614641df92df06be15542dc86af1509057e61e85990aa901b61ae835b000a0ae417b8501077e0e64036815f0006153428e8fb72306289c84e415f8aaa4b7c2ce8fb712be460a036c2b905ee0e641ae955f0a020efc02582e50b32186c309919514da01b40af8a0a86bb001415c82f7077e082c1cc835d0c363f648ca820f1816409a1aec20b0a024bf496f9015041e3eda1adc2b905ee14041ad835c86bf20cc1ec435d873247b494491a086b7000c172854d0a3a0e648d0434b8b4a230215cc00505722fbc71283bf1bf6157c12982f71b0200e45c585a51b650ae65f782b92626386215cc3bf2abe10bc98982f7082a0d2c017835b23b247b48d784f928ca493432686f722721dcc15c435ba3e646d42af84ab218d0d2e1608fd885ef557c20a83bf000a46ac8ea91cf1f960bdc21791c117de381c01784f9249a519437b864d0ee644b415cc72f057202a217bc005077e46ac8e7955f04a60d2c7e5803923aa13e45f782b11c0e02a417b837521610bde20a86f70ee61cbc17b91c0869747540028fcb04a600e489683bf239e51d48d542f788564722052d1d523a60734a5a8e7f006a07542d084f90eda1bec3dd952b2356492c82f80a50ab21c542db8f1115ae2302162cf8528be423a15bc34506820d0c527425f800a53c210ac317169d07860de849c832b13e45d1406b832a01ac0f088bf024a52e20f0d3b100d506563fc806a81bf11f4639406b8b02265c35780df29762a1406792e727664f442db81e1042a154c2808025079201ac0ca8a7d1171065620a8817032a055a10aca29150907862c095692975037e2c094bb2ad21604a5d92710b0219b491586af03c2160435781b301be48ac04180050a5a10f445a88c5117e230c4838f6f1f1a) (ReplayFast.packedGroup 6 0x7d627e84f923a9078e80281f72289075e486805c813f159c2b581f2809b124466b4015802a0066026804701d900560ea806b0032005400980ef05b60404172887f013e14b400188c310c622c40ce8a432452078a04fc06b009a010411a81e500d60b9416d88c31162075400c8015002603bc0808863013e093a0eac2e100d5030e01180c28383390415141a78c9249ac0eb412580d6501445f806b05b60494458419d8d321a5450f418784d6501416d8831004a561445c88c5291e17643468b77051207940c3894d159628420c3c025291e2ddc14481e5106222e4ac288c50bb2218c45893e7244218220bdc67107ad05760d3824a82770fa40e0407d81de055459d4029830e07d40ae8029166630e409d842f0862001403e8bef008a01cc095898d137202e42db8525224a41dc0bd819d18e212dc5c48037186207543458a531ff507d609d8029085e01f45f785b7024614948919127225a20fc8954187805202ec0aec029027610c4002815c805300a403e8bef02760114039812b03ea4acc2db8525224a31dc11880830246089c25b923d166600dc5c4866f0c1e075461881871b1108c6014907683eb00a403e8bef224a05ee2db890c805305e4002807d17de04ec20a842b05f6142c6178b3300be00a42db817a805310ac0bc841500524acc229865d23f616dc62d812314fe09ac05c80fc83ab29bc4ae926514d105ee486802880fb05ec02283bf00f905ee002817a836b063cac0417b82760dc40bd8045078e04ec0ae842b076e0ee40958b33147905ee0bd815d222e118a0bdc12b027605740228459086205ec8a38b3323164f44073826b0bf105ee09d815d08620d2a0aec15d010505de27c853c82bb2fbc1058525226e398c899913914663e4a03ecb0b00f90516035805c82770114a108b33027605e490284d5177214942db8c5b028a0efc0bb826b02f621fa0a2c65d0106082c8a383c7118202e40cf82db1b0e0984157932d10ae198c2c98491102104ee02280e9027602e405d413b81060114a10807d028a0cd4022807d00be2ee409d81a5036a445c63889091b3904ee022920100fa018c91e8b33050204ec1058909199a3ffc81e91131cc641dc046856103e90516032911922820e5c89541098c8e119c249405d80ba42a2081c20b01063d8a037c06f0335017600290b1020608c421582311ef201740ea815d02890176118815d1ef20424081805d167e08d40a2d55f028908c60ae8ed52156109c084820b22c105760ae8103085a0d5c5dc823086af0424081805d046a2cfc0ea415da626040c216805d0c3611842209080821305740848357262633da1abc10302ba1054084832700ba4202193c51d088250c41c3801d25b213542e7890b10660c9a084c15d19ee0174084804f2829042685890ad06de3de4279805d1ec6040c072815d082a369c15f82b5021241d483395851682171437e87c303aa11041ab92510bb90d5e20a86010bb2117c959835686df040c02e8c4928290756856805d1fc5057608181d5046231240ea805d1ec6057476a81d50462013c081842d01ca0afc08490752b0a49444fa423180ba50ea0eac05d02ba3b5498981030c3642044858d3282bb040c0ae861b03aa1474220838708c628042aa41d5800a01740ae861b020642042158d27087a228a0aec05d1b4e42b40028fbb03aa419c0818441215a01747bc815d09e61f0ca1d842b08c21804a1190b083ab040c220805d081e10aca1d415da1623de437e805d020628ec7b1843d0c36349c59f9080820742c40ea805d020600147bc815d08623b5451d820b1ec610f40f0c61b1a4d057600290a70b8642ac02e8da71ef2420c017815d215d040e85385c303aa105437b86fd0ee607842188ed52156036456e83f7213e10ec1df8e4f020642ba0f0c6ff0e92075420a805d1b4e420c01884fb06dd075685390b1000a3de427e81d51daa078437b86fd0ee61f0c09a41e183aa3b540028f792162017451d820b1ec610f430d8d2706f50756853800503aa01747b18da71ef200bc85890ab23f2137c32390ae83ab001485390b12626420c20e8c9680bb0bec02e838d00ba420c118954a80bb08c467b82fb04623b54041822d1ef242c451d86fb0f761bdc38186b717de42b427980392ade3fac28881e108562afc84890af00ba0b3c166907503aa1804230843b06fa14d46c5924f0e25078617d8231010608b40f090aa8463010403e8281010601941ca82311ef242ac105908315b2108c858423184622ee4538439580ca020c20a843121060e541188a70872b020c105913e871b420c002913e83ab075437e87c328460ac4833437ba14e42c4002908317de0dec841841f22c10dee06c8da700ee26421bbc51d0141084698d821086e7068c6408f6286d32c2c61743638d724bba1b0c4cb1d150d7e01e8fd086bb00ec01c900086b3136c26980a080f301e43bf434b84d601ac2fc432397a228ea153c66d09750a8e33290c284832bcc0f085a3016216848ea8087237d078685390b11ef2021c76a41a184ba01aa0b7d2a5033d050e2b491e1084e3cea08ac01d25b1044e01c94748207191c3e187970bb6126c3008afa81a324541518491111902862a980030a9901fe0168143005a01fc2ce800317de4aec0358eb11b6636c46b68d9f1a8233cc929407f805a140491185550a9a)) (q (ReplayFast.packedGroup 6 0x3e7c163821906ea1bdc381871903c64cec1ea82d31e1e434c3fa8805085a0eea003c0070466036a003c1b503b205bc0da8007014e32da003c20b22ba3e7c27c805d1bba00bc0e986f70e06036c8a281b51cd6027c12e9043000e08a4802409f841645747cf84f900ba377401781d30dfa1cc437b870301b6000c0b781b5220a098c4c6822903c6457c1638649013e095c175831906a220441728d2d125105be002816e83ff07640da416f82de3e7c136820b228a01748ae84f902ea37741ba86f70e060b3c1cd90050452456a0bacbef01b505be0da816f1e1e00640418ddd22ba451402e8f9f09f20dd41cd915b22be09b410c86f70e060b3c802871900460f5c2d982e9058e0b4c0ff82bf21a626340ba43d7a28a020c6ee839b27ae0b8c2aa915a82df020c6ee915d228a01747cf84f906ea0e6c8ad915f04da086437b8703059e401438c81b501de300c30d888507aa05bc17443d5858e0b4c9a390d282df4f5c195816f0a9d0eee3c99154836b06d402e806b04520174035820b004a40140da822f1f3e0eec13693b30512032c11992991bba015c01784770a2e4b548a243bb80ba01ac0da80030e4506d68ae805d22b616dc0a141ad896e06d425c415d835a057206fc0df11d50bbe17784e487130e2479843b9815649321dbc26b02090eb6a41945f1b010eae11482d927ae4b4a153c12500b9065e0cb818f054e11e21aec35d1d310ea6934924c838f1a8c0e343a7885203821cad34521010e267e391d3237a021c8e54387954210920b6c42b088205b21b1c55507e10d3e0438e74869b21f4453848f11590d2e4da8f52868b14041bb431d874e380217ad52505d10a0e28e836284eb0efc1ec4231817208c2139d2a11b5d08b6116888684d3500c460422d901a224206fd1fd11dd036e5388bb7222e0f2406f8025176e55bc06d9147007e0a0c12e86790ce2196c06f802515ce2edc06d956f27a219fc1169147007e0a0c121825d25661dac05c8366845b451c2328463079200fc256834d0505037e5db923d228e036c011808306ca00fc1e440db8b6e2edc04180e7045a09a4ab782fb247a297418e82db05c207441998a5b18621bdc3818719070e141c1a580db04ca209c55940db80e6100c02a834f021a17b41a281290dba1c7c65493e70b8a521c5e4827304ea037c19d80db05e90d2e345868d10220ce41a54387976e020c1708c3105b60ccc039834f24fa459a1a7c08312121b8a1a6c3fd179d0c763918082822b110408a9430848b4f44581422184c604120cdc003268a06620bdc26b02f61fa2067c415195627ca05bd5690b1e0414001953b016e1be49d992e7151a28a44ac82450442033ca838023020e0c72067c0b727660414ab48a29044209ac001927126c61be47d780cf155e4f5c2c78c4d089a02e44ee834e816f000c1369571016e2fbc0cd8005193e282c8e48fc31bfe405c8c291c709ea00bca358ac6833702dc5f795712ad255b42808c02816f55c4082927126c62abc9eb858f189a55a400180b72ada4a94449819f0032348c40140b7aae2041455795690b1e313491280cb000a09ac05b8893174904161a6800300d62fbc7588db10c360d64082819b0b3a0e1c98984ef07910e1e6cf80051ada354c5ea80391a82362c5978d90820b000c035834d26aa2fbc30d800508ca3ac40828d6d1aa601fc6d993bb1b410d365f7800300d63ac46d5419b800601ac1c3819b25ce0d321c3d569000601ac02e83c925be349c9e89225150a063c9ab419b800601ac0cd93b3069b0174557953b0dda2a120cdce3f2ad2000c1a6819b033d0d360ff918926fa0ba204fc09f06b10c1e43b83e910e90c167e582d7814a0172156cb33208d050e2d088c081b303645f38fe481b32fbc06c82ad080503668fa91d501b20e5c8d040d9855a4efc0b991f323da0b5c55f91e104a6036474980830416050c56042d797de47d48bd839d23a90ab603291a117de47d41cb91d482e713e4a81416d870e0e2426e811482d30174132806a815f02bc156884082cb543c10f821b1afd04060b9912c819b482c63d8c7d059a2e32033c105002302cc06680e500ce05b4095816502d200441839560819b00140668067016603ec63b816d025605940b48101060e0d340d2927302f9069682d8fc3224a37fc8e191c923ba46e40178f12819b006c0664193a4e24cea066c16502d20c1402382b500ce05b409580b3020200441a6937b0256033464282e9022f2abc16b40cd972202ee0168c0280cf02ec033846100ce186405d81690976117205dc0b91671019e05c8b3902da011c09583a901f6033408b80b9017605b49598395058204ac0b28169008e069404c8c130022019c90d82352abe420208bc16d2566115c15a812b02ca05a41748b4d02360d3404c8100819b05b40238165072a04ac0b484650c32186c98680b3022e06942db819303ae033408043a98166045a1cac04702da04ac0b281690166045c5d681a486cb009c0fd8364871b0afc21b407d814e01f2043c419010d0666001819886fb13e4925437b8d2a39ca07cc01301f1024e215809286eb00bc1ba40ab807a02aa1b7c1af14b10d5e22983fa869704ac29540d58116035219ad00708710a8e05c825e84c30984455853511510986041855504c236bc195806a84c30cac7584231866e20c20fbc6472175) (q (ReplayFast.packedGroup 6 0x1f0c09a8e7500b2103c96c8e5b09ba508c30080a080b300447188e7f045e015c51d86f709fa1bf43e18719087639f402c8e5b01ae2f342e29367268e0f4ca119231035247dc4b1864312de1ba202cc057002238c451d86f70ee639ac11286ff09fa1bf43e181351cea08bc73d8e7d28423514a1c8013286239bc02c87990fba119c73c864706461324548849909861704096422f9cfa08bc02b80111c6228ec37e87c31cf2191c19184c3099614d412c422f80221ddc718422580ae39ac215834f1cf1087631284e4841b4ecc0eb41ff800640820ccc1990aa90516001814482e713f40b941c986da004209fcf8f04a9038e1218321027e03e47c440c79bb6072406380cb01c64ef208ec2fb023a07cc10c8ff083e71fb46f041ef882a082c17d880103de0c9c0f8c3a700f107be7578429047d047608e8fa283d3001c20b842303224704699807882af055c4d141a5800a327a0cecd7f02b236c4969820d1b1d061e326807082cb191c1a5415fa7662aca0acc16527e5040e34e819d1441033629a85391155023668d8fd480db14944544011857e001c02b806d02a6001c02b82bf00da00442188bb9019a0f1c081815f23aa47347e487cb02b21bf45518731011a0c6c82e82eb04d64b3a0afc01108622ee4066806d2626057c7e3805d0b6e09ac0a1415f88622ee40819313060a35cc99984cb182e13ac5f0931324de05649ed4103a626391473e8d7308d60172066c06d002210c45dc8c1709aa13ac1df80cd23aa3f248e691a9020641740e886f70dfa1d343e194530cd2119c97491be8207004421891cd17723f248ea83bf00da305c26a84d309d6074437e87c30cd2057c8df40cd80220efc218806d1772305c26a84d309d64c4c0668fcb077e3ee47e2921f0f7a1f0c0818f69030e3f0420c9444830f0efc218815f81ca4ba4996927316c1040e10e82b51f0d03364048d730df61eec2bd855f0206469a036c01108622ee49898f91020244ac2928d728023033420a842f224a004400291c902a601b435f8fc3237204ae51b81d080db3f1c03681f5180d01b68e991cb0cd246f2008c01100da03342178bef045e0692066cc61019a31845dc91c91f86471c3248d7320820172036c005025601b4630912523923f0c8e291c70c9235cc2ce865d13fd01b620a806d224904ae0028011025614045f783af0349054e54e81528257180400280cd23923f0c8e1864b0b220ad487240cd80523242057c15f287100460668011085e0014095805d00d609ac4c6826300ce061c0f485b72a7614040f0857905c602dc0f981bb25a602bc5d341e98722078a0c3c40b097a30f41748c651645033600881870972063421784b70cde11349d182291872105400280cc830f0044114805d187210bc20a8005024a09ac1df8917019900460c382e5009e4814268818703de4e8c63086a1187200145c781e90022280c205848c83d318040f441ef85ba345a0f4d1c91bfe3f0c8e38e77005e19241b08960830f3184892818700ba16dc0f1d0411151061e0028c61009e481426882e105b619740c380111956201432c91dd0412215c4cc418785b60b842db805d04d6061c4c341e18a0255b2050c501014106d6027842f0fea32aa0b7c5b7046a52cc454412f89da3f22081c5a100b9015e02b82bf00ae001c097810302560ad428083af057104be0818bef0565040e002810280af001402b40dd89f2493202bc0dd0416001c17d8f63087a140428f805681bb082c003800501ba020c02e821904163d8c21e8d5d25a6381c16382d30fb628246dc40dd80ba082c06e8fc717de10f40f081ee81bb14b4143956f1ec5027e6ae8e9b041e3ab2003c00722ad015e2a895690141001e0978007209a015c04f844122aa05bc54693b3058e03747cf8503044a55a41bb40dda2be017400380570106377404f802f043213f40e986f70e3201bc06e40e38032038a06ed15f0b86434c06e82a082df001c0978057013e55c40b14057825e09b4003809f0a3a06d402e820b000605bc6ee822f04523e7c8af9299200a4ecc1ba80570dee1c0c3b981f1058e078c21d838b1f3a007412191570c3611044b49155055e434ca16841922b1078e097809f0452001c9d9844682df41ac50b412f800a3e7c04f852d000e0de402e9299025e082c00182330452377480283750dee1c0c8ab861b05c2296c1d2927d0ea21f8c521860d0bd24f1a097c16f000a3e7c02e809f2532001c0418ddd06ea1bec38a93451d3a457c8ae837922ae058c2ce852d074a071c456829b0ea61924349812e82df00147cf805d2532001c0418ddd06ea1bfc3629345200a015c74e90f0813f16dc1e48007154206d40f1825b1f3e027c8ad805d131605bc105915d09da09b46ee83750df61c5478841e3800e3e7404f416f80ba020c454821f1bb9027e0da816f03c609ac04f8387000d078e0b781b5196a45740da825d208615840b78f9f00ba262c04f820b174105be0ff809f800e01749a281a3131622a2003c05d02de001c04f915b0b6e262c454821f04360a1c6ee88fd1f3d027e02e816f000e027c0f48b22813f027c0038266813f457c8ae800702de06d402e8bef0c36377404f87e91eb2078c5f492d305ea441480280050c92084c4a589e313fa0a2c45541e385b2027e5f78ddd0c364a648af800702de06d402e800505d2) (ReplayFast.packedGroup 6 0x6fc0b18bef27a20a240c785bd121a31ec02b8011029a07d40e986f7230a50f480b41e385c606fc0f14165904a05940ac41e3800a020c2fd8c7d032601aca9e923f0c8e280c1a585a5115106fe171819314da480c0d193b306da06fc0b6904d08ae11544f889a300223fa20dfd203032629b40c981a303c500ee01d800683271aa40189271244e071c0c982e305760a3446d88cd07c62354839859910ca22040c089da8327064c17182ba832700c435492270b6e282c2cc9073038e49c41a8886105f222b40c0887c822f489c50540ff80da087c01f40038582000c15f83b68007186c0018067008e13bc07f846513361abca928193169903fe03384ef0c360d64160931301fe045c3fc87e908c6163455e83c1077a2174a3382bf0441045e07f81ff0006186c17482b512e606fc0c6811684070e7c4f540ff8006019c27780470c36163c9eb82e901fe337a0ffc51f00060b04989820303360b4c1e082bf19e208820c9c003100a064a0dfd35708c506c60d887f9025106c6094827d0f5624e443d89330362498c2cd81bf057a24da094c87b127223a413e8903061e1d9c3f3836f0e721b8408681af0d3233645218937025214b429d839b074622b47c689330d5e49e40ff89112686236a141c58307ca3ce213ec939061e1cfc13e890306de21ea13ec32b1189099e5f6805c84b709f440f40ab86be02ac1ae42599e36419212bc995134a25144e689c284ab1c9494b423fa10a2b945de422fa49a1bec3dd94650e3a40c2112c0390321038e2db8af31151008e01180e2841f008c1b241eb8046125a0e4c023070506de01189f6820f008c0834199804632120cac0231759009e011802683230ea45c940438bb2010a0bccb610ace31ba0b7c87701e622420b4c5a116fd01b603680051add01b66e6806d1b8e00f46eb8dd91ba6127c3a287bb1366367a036c16f039a05a40bc806d1ba505a60b493131ba105be0168169807e367c10d8dcd039a05bc6eb859f19222e3459f8dd31bb220fc6e7406d80da350a059c0670cb1026605981bb013105161ac8199077904f60db813d066e07aa096c4531879038686490cb0c8e430a060c3230996096203ecf81073a3dca036c26b00f900fe0368029079201b401f802926e2036a036d141000a01b411a812c80db16dc03680e10b6e37540028f9720f6149446080c11c4e157c1df9120825b16dc036c06d000a3e5c5ab907a81c34d246ea403b94f210742148f2a8063360c0028031028a331201ac6ed016d00c6070800700622b6420a85b702d2006c53d8bef006a4eec53c832700f100d600d85b7000e05a40188ad914f6186c455859d1e6608bc1294031806200147e44031800e05a400d859d0322065401a86490e1600ec018812c806b00d40028f90832b00147e54191800e05a40028d0d1d3505a60b481c9000e0b040a281910f821c045778fc4832300d42ce8101098105a68e68145828a001c070c0e1005a16da0a2c0350b3a05140b4810103222b6400292f10e163f220b4c2c1028a00d400d859d010604040b48ad91f9235d4018870a82d300d432e801b01c2019c0238145082a108c20b848d238210349ab4145806a006c2ce8145007a0404041805d0432381470384230e1505162ce80051f9200d47c8893d0f7e1d246c18d750062127c7e5412d81063572070c145000a09ac01ac59d000a038402c8d83006a3f247e28d751f9629345bf87bf0d9e1d2424f8168806b038402c803503ea015c8a586ff0d9e04b40b4d211032904b60708059006a015c0fa914b0df61eec2ce91cd249e4694070812d000a051400d898902d1038611280e100ba006c10791cd047e020c702423f84322b6421191d4841f0384112803d028a017412e859d1b06083c11f8d95043228c482f423f807a16742b080c105e2381a107ce01041e4162112c0e1028a0974002801b1f923f147b4856101063f242ce8d7500620bc47e540e181c216dc0a28bef00ba0974002859d238e3f0c6ff9057041f158406040e180ae001c0a2825d000a16dcaaf83bf0856065407083551f9103862ce81f522921bdc37d87730f7603848d491d5239a1d5c8df4195800a16dc5f782bf029a015c2ce8f2f1d363ccc51882528203054c08040e1a49e0df4828409f86921ee201ac5b7032a000c01a8d83000a04b410793bb01c24d1404f420f80060654002836d044a00d42ce80591156083c9dd8f32841f13fc8a586fb0f762b642ec84c0832b000c01a836d1b06001409682531c0e01e4112890b268a472480f820f15b2105420f8115238100d61b68d83000a04b42ce8059006a16dc29680031c0e475403c8225268a407c10781950eda22ac37b86fb098e15742ad87030f760afc9e384c1225a19140074035803616dc1b68005044a242c27f836d00b200d46c1859d28be493420a841d0df61eec15f823f249248345fe8115237d08fe8928b471a66448a117c5d91ae504be279812e825b00140964145828a16da096c22f025a015a117d38d0b6e000c2c793d700ba01ac1db8169162608dc12188a7061e000c0358f8d066e260a112c61b0a8a1aa45f78003244e05a41e282831805016602c812d86da0f2202cce7700b2001472240599cfe01641178e7a80b339ac73f93131c621ddc0088e311cfe0894735822f1cf650e400b805714761bdc3b984fd0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d600d8075219200c46d84075a17e017430d83452136006c63a405ba19200c61d1805c80372fbc041820b1dbe43240028f8300725184864805d00362ccc67a401ba11a3b7c91d90cc8007006c03a80af05d21ac4913800301322a1401840038006016a057c0af18e20b6400280750132000c00d80310b6e2abc1db82b11b32312c2318c870086313a057c0750b6e078400183c8814736846b68dab138e517a03ac6a9014616d403a801b013202bc5058030815f028c33c858f0426068a051c07503e2006c04c80311416163c33c8bef0c36084c0d24099813216dc35780030b72162c05083c8813330f430d85b680b7001467d4035913e01dc43540038036020c001401384ba2cba001c5b7005a016c2db80050026000c30d8359003654ec5578105044200d4a338d0b013216343f482e8813316dc009861b06b254ec02d8aaf006a0014110946700060414685801b021e010c01881c705d24acc2328a0b0b3610545dd945f043d016e00d85b70026186c02d8be905d201ac358832d244e4624051908080b716dc009805b0af202bc05b80990c36119400d83c1071a51c459f8144816f006c557953b0dda010c1ca40af875616da02dcaaf0b6e004c30d82d9184607fc0c693568027016c00980b7015e300a05bc5b72ad20782057c013016e016c00d8c0b2afa0efc97381a12639004e05d805b003616dc99d8013268a02bc60140bb80b6006c2db93450336010c01881c70b3630cc0fb9256816f016c2db801b016e4d1405d40b7a71a02dc2db421f9f063dc43248f8480b730f4018801b00b60694505405b8b6e006c02d93b300864c7210ec06d073e441a109c01b0d520b7429341ff803652720f8c6a90b7107be326864b01b107ae3828cac83d30f2c2af821b1a52510208fc647023d078e21893bf00820fd41e3411f884e0502079c1e913810356079811f01aa11f20dfc315043906ce27d8a5082071674081419d80ce537a0a8c4d302a103e600e80f8833326ec1a2419381b23892073c0e7008505ee296824082af082c1b94133862e04ca06ac03301a903fe07f8c6a81d3033c4224041808203a20a8c4e303d5021612e8084828313e49298141266504e611a822a826f474432391d280330064011412d800e3abc72f841d0f11046e49b83e5122104465f781f1000d042e24791c281ef2434008836d180501262d182671db9010e08885b70222042c07b8043019e2c8c67492b30106012414781a3125e21dc0f2800505b23fd44728d3b07420542024c8a910c2010c59192b3114e033c67482d911360fa402441118222045e0678554822301ac02180cf000a044415a898d010600540858aaf02f6000c0cc8c03268a4fda088c031019e010c002810b022201ac131826b28ce046c6c3810f033e342c18092b30d62045c5dd898d0e1e071c1cf9227034a01b40ce859b03de19241d64117822e00c208dc11100d6033c021800504c609aca338d0b05d104460678358821f541c969410b808601ac002826b005a16dc021806b000a09ac05c80830086042c959806b000a09ac1df8373021e010c08592b30455043e02180050106042c959949b01c6229c1a6887d256a120caa040e381c6472a085c06b00860014135802d0b6e2c8a07bc10b1132010c03580f711aa4acc4658df311b6001413585b7005a043c95988cb26aa22040188083062e2eec1cf806c821f001425287f510ca220403b831700d903de085804301ee37cc46d40f7819e12bc44c8043021e001463880f702360b54231811081ef236434b84af0a76001463882d910ca232c0d980771ede01b491688cf0626234446485ff054a1d6c07b410f819e236434b88990a76010c03588c7148600143f2826b0f4e092c05c88808217010c59192b311aa22640678ce911ae219408588c705b22c8a085c5371026084c5cc4049a4c61e8c3908697021a527c1288b108087010c44c804300d60cac19b833914ca010c035832b1646280445080c50b0e2074024852d066e21f4190889d02620ce44568625113e06ac06788ab0d320c3c4308fef0302120439c873d0e6a228c44d87df176205345cf810b0bce22946118453268a147c2ef404380d60cac021806b06720c8419b89ad061e033c44088cb11b6232446c93ed0e7a1cdc3d387d5043a233c087812d049604e2087c8cb27da1cf43d387350356033c46c869911a217ac23f857f049623543c0852d25c5010e035833906420cdc067828d1206221c47589010d1a1894098804309b217ac0a6879f021e2c9c09c8e390961043e14689ad140223d414686a7021e21aa021c06b066e0a34443832111d604c419c89030c4a033c480868d135a0c3c353886b0086276c0ab81391402114c1ab88f511f6031409b88df056208e20abc06b064223ac19c83371c7200140ae40438d1a010a0a6c625068e1c9c19d827126b1033e0c9903b00d60a8c0c982e3029a06fc067843902ad033e17181bf029a064c00a81e3019e268a0f1c005029a01ac0c982bf110a0b8c0df84150cba3e9c64e41bf800a01ac3fa82e3032606fc454887d14c6078c30d814d0326036c2d180f31346115482641e3837e064c0358885113a22a443e861b057e1494188889e837f186c0a681a305ba480c06d414d85ba078c280814d03260cf20a6c19303c6140483e81e30c2e064c136836d000a) (ReplayFast.packedGroup 6 0xc116427d800648fa139c003072109c6001875884cf000c1b14263800625a2128c00313d1092e00188108457000c11542498006268a120c003291d08e60018a62845f000c19942258006164a110c00324f9087e0018d888427000c61842098006318a101c00312ed07fe001922283ef000c52d41f180061f1a0f6c003121907a600193d283af000c43b41cb800623ba0e3c00314d106d600188fe834b000c448419d800629ca0cdc0031269064600188e482ff000c49b416b8006214a09cc0031385044e001897a81cb000c53a40e180062952060c0031561009e00290bd1f02000472a90cb00b6037476e811f218500061df800500b6039407080011f02428c6d7802f28c900060708001077e0174002805b0b3e00c46d98d6d1b5a02646a980c10416068c7d7802681c3017402d80e107460672072c3bf00ba016c59983690187009c042c19b072e0382000c003077e01740098027010a00040be40278006075c010811a800302d40028001077e012c08980e5075e10bc061802709aa0e0496e4113877e0214a9e80050002019c02e811302fe085c85d4113800614cc48b81570271021625c8a57096d00060008013935e016a000c05b1efa0efc08983cb099a004c2b081911726089400087b9159e3b4a009c01300960efc90284350226072c1ee819f010a40d2089c05d028a3b647be8021097200e4089848b0235044e02e83bf009605ac02d8a49099a08bc5c581a101c1004e001925b00ba0efc025805b099a134c28283711db224640d081c11f02428c07080390226064401f903902d6004c25c83dd03ad06862cf805a833b36cc3238dac83374274323909682c7000c0b14187800615520bbc00504c5052e0018306828b000c0eb414190fa007e00188910526221a005c4f90b4a0f04005801f17de46c492787b90f821d3438081d3242a0f345999196803f0f0427c85a5003e0e641978df8803f000c00581411c3637bc53683bf0416007a0a0c4f90b4a0dd410c86fb0e2a1eec14d83bf0006169446080030172493c92584c11122414c18b825d223d002e001800b0436169446081cd072e328c8cd8141077e09ac738830f0f1a05dc4d0876d0df61814301855d0ab61c543dd84710536130439f81ab0fdd050600583970436289c8bf400b9666002c1d18e128017000c2d2821b115214b40e683a300160efc59982351bf207a4abe400b9666000c2d288c1039a09ac18783a3043622a429684f9046a352459f93a32afa1b243c693db02ee1db4705843b0796002c04586f70dfe132c3b9876f07ee0fac95c92fe825b04b47e28bef1fb60e5c5998fb0825b35ec0968fc507323ec430d8344825b3f6c1d18fc48257000c6188a5b049e0cca00cc2c1016604ac00c85f50ce610c41df8c1701721344402838b07ba024e834804280330064008836d02560b04059949b008e019ca77812d15b10066001812b008e0b04059809307460e7410d85a9115208d403394ef028210c460b8805057e1344a9e82e105b601b41b38019041105066ef89e11e5a20fc6f140938166024c64c8f2d0282192458b4141858202cc09580931932169426087c10e0235cc5968ff48127000c09580b3077e050404985a5057e197449b4093800605cc21891f523de46dc7108c7d06ea024c37f91df0f321064234891907d2124a0a0c0b302e602e41df8431025618f40a091f523de46dc710864b06ea00fc06886f704ba119c3a6945320c9050605982bf030e00fa095c2c10166017404c80f39f020e8c6b640b3800a02cc9898099094d02ce00280b301da0afc07941198006259c53481811355045e1f2829881e7041c17080f3020f000c08b40f3816602e4001865d01e6204400280b3131a005498994ef045a00dc09583c10492502c1de952f000630c429680ef0c360ad452d868d103236244b981190666041c0f686ef123103ce001820b0cba00140598263002a4c4c12180bb2766186c033896929de04ac08d80f306ce44ba08dc003023504ae32e810106ce080c03640bb800654ba059c0b7167202ca05bd313079102be29980da813302bc04c80dd016e0efc05d40998132561409581cd057e122c13588c4813302bc04c8040825702bc04c8067008102be0e680af0a662fbc84e90cb020a0e4c847410588620afc8a38041091619740ce94f1118902be62a805b01ba36cc017924d0df61eec05783bf214a0afc245921e81bb03746d98105015f02bc84741059b664c4c01890ca81bb017402d84f50a1a493437d87bb01ba167c5bf83a31b59037605b805b09ea143492686ff0d9e4c4c02780991b5e430c72a80e1246605040a58419195642d205dc0b72626073402d805d017636b41a590c31d56428205dc00300b6191c02e80b7262602640e680bb04e6246446081b5241d02ee0179465248d02de02d80b72112191c6d0802f013213d40c8902f07922b3483892af0dfa1f0c33490850166039493940b7a8be108c0578dac81331054218842d0132517c02d84f51b424224842802f0c8e170c2f187d90e02037204cc42d0862105402d84f50106082c56c9089210a191c095405b80b636c404c8bef2191026602d8db1013242fc299909b05020e4c846405b813202bc84690bf2626016a057c39f00b902660018075211a0264864800518da3e0c85f83c302c5026603a801b1459)) (q (ReplayFast.packedGroup 6 0x2dbc436858301ba036442f80c901c20b8c43583170e7614e4172886081c300cc43a8b6f10da036442f81d710f20a0c3e7873f1a4a549443540c983ae00cc43a8b6f10da160c06e868f01c221e4064887101c617ac1a1862508f610cc3b187830309032643c803310ea036442f835710de12442ec952510aa21ac01b827b01910386019887516de1aac06780e108ae16f41b5818d031e207c68884d10a92076cabe94c081c300cc43a82e310d60d040eb8b6f10da160c347887105be219c2f880e108661894071c85510d103863c185ee81bb075c1f2932f10d900ce257814b01b2217c06e8215006621aa06ec03301ba08e2019c0d910be343c3d087d50dce1e7c393848f1a6209b49af8869047a29dc4418afd1a6e334c38680e10066035c36c40e181b2217c0df82e310f1037606c8d3110be076442a882b10d10366151886281a7052c99040c9970a0a5a05fc62f029d027e0358266813b14ec1504021aa7a00841e083c9013a1a94967832501b902760dc9409031e081401083c9271e0f0404e93cb00550246048828c8137001c049c98b211602462d481a080af474c2148f308017002c02b805c811f191c01c8323099602fa02bc36d0016015c1df8005005a024420a843108560e24097817b011e024c7e291cd28664692049c36d00ae0efc0498f231d363ccc7958647146211a4069409386da015c1df80931f923ee47e0809f16fd024e01c8087146246fa047d1ab1f9647540478252812300b41b6800b00ae0244035828f01c602e494b953d091a1fe4074404195ea010494b409186da002c008802d000a015c1df82e105ca0b6c9b48021012602e404d829b016a040412e80c90bb2024409c40c99f96475482a8ba0816b092c07289390226038442b82030595026e0588af50092025c49c853524ce247204bcaf502020ac409b85a10a6a47545a490ea81270a3443188c5118622d4458853502a64cf2038c09b016a025c102400b800a00b4000800b005a03641df817d0cba07b41ee83690086059415e400b877e1fe400580c104820f740014041884e0122005c02d000202e406487f900420efc308816709a2024c143800b00820062005c02d01b201c41cb83a3001605b47aa80f0801700b400080d9021200a417d81ef00164662049c02d077e2d2c1ee8b33012503263fc8021005a03641df845908a600040b3811f16960f7406480e72a8d047e09180710b5203f206cc02d077e001408f800101b204d40ab81ed04560f7411a9069048a0b7c1f0413586d207b206cc001023e02e412e8005077e00843fc813503c60bec0b080d90c76002c0b3864704a641542bb87b90f8248643a6870122923efca858f6d04da514c244822c82cf046c1ee824a81b304d400280d91fc20e5c5998fb481b304d406c8001077e078c3fc8021023e02e412e8167072e06740d881791666413a0d8cb33230106765998f1e82f302542b187db097e237437b826d0e9a092c11683b3076212241e591992afa40a20b3d1b720ca3d3446e956f2055058639280b10b52169402483e5236e41941c787da826b058401080010ff2092c09a811f02cb41a40844161800a04d411a83bf00420f74abe81090235002e1df800b025904d61df8005023e097400080210ff20064021827d04da04d40b2828e826b1c9405885a90b4a0964024411f823e0efcaaf817d00061164145411f851a0004392816700d6082c14685a50b52001405881c1296608d415f83990092467404393a30882477a038c071007e192c32691f4821331f42fd8647231903ce2e2832281bb4e1c9c18178818300b400040bb918a076413582e505b606c2011c2e5004600dc1018257014612440b086e90dce1bac3ef87370fe61fbc177819c8147044c060824f01c102462ec887903020672015c05d0056505404880010146001407980dd00b60aec6d940a38056505402e83a3004d0246993802b80ba0a0402e802b03da02cc11180bb0c36058c05182b9041a082c28081ff068a0a2c138827506520ed45e28217056500ae02d852d00ba0b1c05982230c36058c131820b023e420492a84a70156074c37b86ff0dfa1dcc3cc87c30212045457282e1123623dc56c802b24ea024409a8ece8213098c20a8453285e007456c908f082a12bc02d908902120cd208fc34524ae047ca1c842b059e0e647688f75212e021c84942cf9aa635b46d680871b51047e92b804b023e0e6415d411f9da23dd4726811f212d0b1e02e8281a63a313c1a2931d00ba313c1728280858b1664a1c42bd82fe0fa449942bb9aa636b46b6811f1a81028e02e805b282a4c7484084a7016613e41dc86f70ee6028a11fcdb31aa648ec6d040a38c36058c9b480a308c610541cf843b088241fc11f82c485670acc15cc17d00b90ace6d68f7f056601741e483a321760e64861861b068a425a159c05b09f200bc0e986f70e9a05141e582b32142157c5e580bf206e097424542b3877e01741cf9088854b08ac02e42a1819a0a3a134d04116d9000e001826881ef000c07b42578006095a111c003044505be001816e841b000c10640df8006037a14dc00312310a3e00188a88287000c0a1428d80062302130c00304c1055e00181568517000c1ad41238006048a07ec00301f908160018204850f000c4824281800629b20bec00302f903a600180e8845b) (q (ReplayFast.packedGroup 6 0x284a57822b115a229c44b8081015e1ab414780f5115502be198828f0d1e485c06788ab054204ec01f864919b902860349555112d01a604180c9013222ac0348083030e027405780a1005502be44b8337018e37c401f40a1915602644568033006a02740c38069112e02840d78d3910fa038c3f7803f1f36408c39a8321114a226c393889d08a632fc9ac82371f390286050809914c9028605080cf01b1028645380350456275204cd53d112d021e13092b280ff01fc46580330142021c46a81af015e22bc46c8099119e06042ec8881027a234c311848505860c4c7f688c8813322bc1188881062e02bc46c8069115e07641658098815f0b940344087810e028646d953d115d021e457807f1196528c043888081330b6c4634087921201a203fc2e100d3010c06e402d834a072c0bf8a8903690096016808700d2001401284bd10c60b9416d88c300fe22d465088b0810f01a4012840b030d01a6049802d805a0b9406780b6805b01a428081f10142061c05780250a5a00b412f82010eba0b6c03f8237016e021c61b8c4d03ee092c06f822d013208ba043c0af010e00cc187852d025203f4471930b188623ac2ab8886810f09cc057850103e207dc47393b3051202f4492819b07a2243a034c32100fd016671d8e81010e3a32012c61b0166002c100822304d60c840508509068a058c1058bef004a34fc1328273017601a418e901100b209b4a75405980b23f2480e81f508ed0166005805901da3f2c323812c81db073c0fa86ff08ee1b3c80c92111d5901a6059800b0446099430d834504d60c84034835902c62fbc0f6801706fd03a69ed894f2366055479340b797de00aa04cd3590e560262059c22302c6186c17082db05ee01fa049c17d054d009601282bf00fd009601282c1005a03b2012c36d004a05f40084025809e0b1200cc0930032009403580150166090407480b71672196464a80fb041d03a6049801901660904012806b000a005416d80e503ca11bc11a40e580d6034617280948167024c00c81d4815f0b840404019800a0afc135800b00322fbc05740998bda290c62182f30d1a039200cc005057e00641354093800a00ac04c80930a66041462b409397de02ca03bd34d0e362b62026c0770065005e01580210126002c06880030236005c2d585a90b4a0f9402681e901e2114c07440f1850e2ee42ec826504d6090c18788ed0c4a193c3f887df06190136010811b05c6116483988f500660a1c0c08888802f0084068811b0006024c005801705c611648398287177200dc13282370486072c0d2816f0099005e01080d10236024c00b80e9a09a03a40f0810881d3413401080d10236000c049800b12da0714230842b06e20f1c08481f1077a065c14440178042034408d81e90d1a000c049800b08a60a1c5dc85d904ca09ac123830f01d208d42968c6103321404a1c81ff04c631340db8017061a10443f381710e7e1fe401b8353036903a6abe81e10bf503460108093041609b425783cb0df24ecc0fc8b6f08ae114c0f281e1012a0a8c07480d10381025614688b11186507c4314093812a024c001409581260254826957d08a6110414394f70166205a04ac0210126046c04a80f1073e0e645e3409580f2008408d82870bb20b9404a40f18042082c20a845908a61fe40f4823103b203f464585a51b09024e9d983cb041609b425780e9045252cc1cf809281d30a641f587170ee1038e01a80e30491039e14682430405038e0a0827d030208e206cc09f0172097c04f4035806a036206ec083005503660698187010609440da94b31b5d034e04180c9819e00aa062c1a9006502fe0f6800702222b644eb409d8c02027204ad3d103d10206171818680670254062802110f602fc43580d9006621cc040885e812b031404a886f019200cc43983ed07de0e1443840c5829602fc06982390426218c43a80d9006e031442f953d10ae076443d86b310d1034e43a80bf10d6031406c885f02960854990892b10f5025605f886b018a036442f809510f60c5c06e887501a6037443a809510f602fc06c803710c6217c109823910ae0764434814b105503762cc80c9817e032404a887a819321ac06c803310e6217c064813327d9032606c885f10d60c5c01988730c4621e401b80c50bb20b0a062c03310e6036442f8483091221d4010887a817f218c062831f017e21ec06492b310e9032643180c5006621cc31180d903ae1a6c257935f10ca16141a3885f029612cc3cf87a506761f2457f886105ce21e42f682db10cd031606c885f0ff221d440d886310d2036442f809510f612bc0a580e0812b54f4431403390c600cc0a5803303ae2dbc1f2886c8067075c064887b0d1e00cc432858508ce036442f88071016037443a80e310d600dc10983171a4a16bc148873d0e6a15c42b787650e221c9c5b7886d018a09e49bf8237012a20a41e788690c3e11fc2e3828481c7075c17182e110f20b64430837b040e219a06ec033019221ec06e80d910be343c3cf87111a620384434831f0c72051c1858237184e219c17081d710ca1614430804303ce09da070cd0f0f421b9c3cf8727091e34dc57e829d01de0cac0cf40dd81b2217c43582130429032606c885f0042206c43a862d03ae00cc43285852ace053c43c82130f9900ce019953d10f500ce0eb803310ea) (ReplayFast.packedGroup 6 0x53cc41a875d064208dc5ed82b7005a09b42d3829506a61cd409081bd24be2684004800d01120352029c027041607340128011046a3a4c7438059167e077a024c02700ea07340128011046a079416d82e101ca53cc41a875d064208dc024802c804f07340128011046a079416d82e505c2009c713828d0206014443194011185009e105802f039e1bdc38c81cd004a004411a81e505b60b840008053004e018c87c91f11e8e4d9c17580e50eba08dc04c85a515e9018e0088053041600bc0e786ff0d9e0734012823503ca018c0129211011e3a42013c025004d018e16d82e505c2094c76e80e50c8e20d4094405380c60b840e6805300ca16840a1875d064208dc04c406589f2082c729894f2141018e00880510eba0c845ed826d041600bc0e786fb0e2a3c440154053841600bc0e786fb0f760b8417282db039a0094008823503ca014402994f3006e20d4031820b0746023c01282d680c7094c32385910a6a028a029c20b000202a404781691d950146048814300b9003e81291eb09f200bc10587b7034e192426384cb0ab615749e385dd0d2a003a025c001002236f40798e12803b000487980f323c5004e0088e168007109ca1a40018002000c0128011039a01a4009800b0cc1004e00e800185c2000c0258013004a0004067807305d1012e009801d802220dc035802a8027000c0128011039a08d40f282d305ca02540018025039a004400982b505ca0ac411a82d30cba007401280010016012c42b89090081012ea23807b04d20a6a00ec1cd0006009400882350562004c4c6800b00960ad421a80eb147e37b2009c003004a073400882b104d608d416981e501ca00aa001c01d0562000c0e682b5002604740088c4107721bf43e1820b020e300c0378096803b004c001820b0022068c94991fe8027000c105816300c6000c0e6820b00e6004ca23888500a1004e0e6801100060c0c15880ff02b2209432482b518820ee437e87c30366082c032821904363832001c069002614b414e82e505b60b84001828d020622c443181dd1185000e00181cd1882018c009822905b60b9415a8885288e2b0c0e886ff0e92018c9d9826d04c60abc00e92d5067e02da001c063002608a49d9801105c20ac402980030a3a10fc030802a800708a49d980110006024c03c8b47241a0084628405385b6018c0e68885288e004c11482e5056a098c15793b3003a4b540088053002e00ec56c800680a74ecc00881cd017d004e009806880a301ac032401380c60ac400881cd046a07f428380130552189c028824d19de4dba009c063039a004411a81e5056a3ddc158944700a60394572801280a7073400882b500c63ddc283823503f607f4158898d02ee09fc12d82ab00a6481a031c2b10022073415a8c4107721bf43e18063008602147f88087021e025e02d8011039a41dc0c380690c02297c7f940878022421a042c06300860192039c2d3010d0196008816327b24a4c043406385ca0b8416d829d0022018c296805f0055018e00881cd2059017e10981f7045e08840ee4055802200aa022c0111ace4eec0c9401b84de01fa008c2fb00d2006c17080108037006c17d806902fa0b840928d3480370154a92801080272b640e6805b211e0b3464d40118042006c9df806500c6006417d806900e631dc40284150b322b645c481ad097212dc008818b0cda046c16d82bf056a004c184804480ab0bec00d93bf00d22424402841515b2019403181cd002207b4064817480530a3443188c3116222d429a823a803700a45f7923d00aa100c9e580652b0a231406d800b003631dc092405585f601a40148bef05c2089c1e48b33185e017c02a9585118a018400dc05d010a006a02acc2f00be21fc02a806194fe049202ac05d0122336a022c03700fe084c11781f7045a092c06f810d0bda1a340a68c728083084c11781f7045a092c3d9822480530bec03482e1121200dc0638b33044e445c5f78073039a0324014802100aa01040058b89105e084c0fb822d0496087c13492650c82071a020c0550052008417d8069044e031c91e890916660b8488b8c7117de05cc0e886f700822e240e6826b06420c3c0de8213045e07dc116824b1566037c1658559168a0a7c134850f02d61eb2020c2fb00d22fbc0b981d10df61c540e6826b061e20dc02a80290042089c06380c9185e017c022914705c2242401b911718e201cca76826d038619fc33c80b300c2029404b80b50082247204bc0c30bb20a6c04b8048818721e448088e704221fba030c1e90236045c030828681670dc421582d080c3176412a811880ab073417d8069044e031c0648b3317de0174061801a8053073417d8069044e031c0648c2f12120b845f7814503da0154005953d0166215c07c825d005209a41014055839a0bec0348227018e03240f68145185e0b8448481bb05da015491e91471666445c5f7860b24820bf40b98149015e0184136850f08ee405a064d23d16660da40a883bf02bd031e5f780bd81b602ee0328403079102dea68846d201102ce104824b021608b2057c209049608b406f848f02b90186617806108ca0ab4231837103060722050c1f7204608ba04cc60b04be00b2043c1a300d301a404c82e3010d02660508069013200cca57822b054a01ac021935f10fa22b445380e11139028603480990066)))) (q (q (ReplayFast.packedGroup 5 0x246f38229201a0734009805b05b60b941708399229a367412e90491f3a006a009c009000600446f38e6d005e082c0e786ff0d9e1bdc38c8c830002436416d82e505c2073492f89b1095202b449d808b250602248a980c5001e08a48bd900d03d62b8c17582c9259e062413588350e5a4d64094400f800600440048de7005e082c0e786fb0e2a004c02d40098416004400b8009001e0074023806700322b6420a8cab166100760e68017057e09ac00482db05ca0b84014400f802e0024001801100323782004c0170012019c023801d0416000c00881cd15b20e7c20a8cab003201da004c0090006073400b82bf04d60064114801d04160b6c17282e115b210545ec8061048204940ca8021130d002600b82bf05b60b9400781e50011003e00e820b005e498437d87bb0dfa1f0c37b8703002e0afc1d0803f0032003a00ec20b005e498437d87bb002e0afc00180110032001c98e821d0b4a49248b740178046004410581cd000602ac93086ff0e92007400182db05ca0b8410580010022067c56c841503e61194010823f00520cdc020801711e1008e00e800305ca082c0118ad9073e105453d803b0222098c08a402384160e8456c839f00ad0076000819f061e073400182db05ca0b8400380550b4a00cc0da819b05960642009c003041600440e680db01364a7421240038416000400881cd004a08d40f2800301de006415f804f02e6074437e87c3002600741358909014e1974170803700b60b6c17290f523da09a40958023226e51a48f2401d83ca0b6c068401384160094001817303a21bec3dd82bf003203bc0e68011046a079416d82e505c2004c03380c1077e01c432e8a1305fe00dc134812b249e039c88e4013804a000c15f81cd002208d40f282db05ca002671380948007002400e80030016004a001c20b004a0044004801d1c421e4437f92bd1ace00e40008dc301ae35340c980031c390076004801d004e00440128daf039a08d40f282db05c2039413594f3106a1d741908237296600b200ec01d004f002c00480111ac2002c10580110096386200ec01d039a009400882351c4e014200ec2e100aa050c2d094f3106a1d74190800c80130094004800b003a47a400e800900160e8c8e3401d8012009c00580251e82002c012820b003a47aa013c009041600bc0e786fb0f7600c41df83a3001654ac8d14009841600bc0e786ff257a009400080270092002474790fd1e9a47d406b800323dd0126000819e801b08dc016400989e6009c105800901d2014a004c02700ea0124029803302420c3c105802f039e1bec38a86ff0d9e07340128011046a079416d82e101ca) (ReplayFast.packedGroup 4 0x2ec573402d817a002c132823704d60c84a79883505c2009c00b802c804f00ac0218b33004d013617280d28087010c02e404b84da017a020c26d0081012613680ae808f09b4050400180020232022c26d027d010e000807c807f0004253403d800217d201dcf9d00fd00e6136824a806b00045d7403384da0902018c85700fd00be9d9807e804f0004a91402384da084a010c26d03ed007e0008672803b00049a6401b8002339a00bc0010161005600089d680270f7403f4011819601fa007c0011f0100260008d6c800735f4000c003000201ac02a40018006000400881cd0012003c13580b9002a005c0218219024e01b400992b305b202040018043003200440d1920327a203da00bc015039a003c13580c100322f6200ac00f0091004e01a814105260c440e5400f861e00240018011039a0cdc1958321067200d402a801f04fa0a4c0d587ef039600b439e8131046e1bac3ae80a702b600e46c5810702b100260018068800f013403440038416001c00482db05ca0b840088ad9082a000c02d8029121231e402280151955000e003820b15de1bfc3a48ad9007a002400182e507420e7c8e8800f23da127c8f2400f84c6105400880190076475408a93bb1875001e0018009000e00640088bfc800f000c00780070002067c18780030022)) (q (ReplayFast.packedGroup 3 0x1402e8091001e0094119803e800300140068001009a061c0058002801b0134000809d019a066a001c0070005002e041800183b20004012800b003200745f78000801707640058001004a08cc00e400b809a000413180250a5a0b84005823304520b6c0158015001a067c14e804b006200bc5f882ae801b0de4026830f017209741908339006e00ec02080210072012402380230d1a27ec22988f88017000401283c88003009c00d823505b60b84005803500020114abe9099006208dc00b8013077e0262005c01b05c20b6c11a8027003e00f400b800b0546011484c82010062003200dc02d00862ccc00d4043805a) (q (ReplayFast.packedGroup 1 0x6000809e801700040354003800200140018033001608a41198061005e004401292d50029002e0008003000a0b6c17280e503ca52c401440038002) (ReplayFast.packedGroup 0 0x182e105c60002001c0030016003400280090006001a006c0030105)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32752 : (runProg 6 (evenMask 217) (s32752,get4 s32752 0) p32752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110 h118 h122
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7350,(R u1 Z4 1)⟩,⟨Z964,Z5312,Z964,Z964⟩,⟨Z2113,(R Z6366 u88 88),Z2113,Z2113⟩,⟨Z3071,(R (R Z6865 u104 104) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4753 u8 8) u72 72),(R Z7522 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1171,Z5827,Z1171,Z1171⟩,⟨Z2351,Z6560,Z2351,Z2351⟩,⟨(R u127 Z3258 127),(R Z7025 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4857 u8 8) u72 72),(R (R Z7632 u118 118) u122 122),(R u90 Z502 90)⟩,⟨Z1491,Z6032,Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z6667 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z7123 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z5061,(R Z7774 u118 118),(R u15 Z731 15)⟩,⟨Z1809,Z6196,Z1809,Z1809⟩,⟨(R u63 Z2811 63),(R Z6763 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,(R Z7212 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3998 u8 8) u72 72),(R Z7387 u122 122),(R u65 Z28 65)⟩,⟨(R u92 Z998 92),(R Z5371 u22 22),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2146,(R (R Z6395 u88 88) u118 118),Z2146,Z2146⟩,⟨(R u63 Z3126 63),(R Z6881 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4776 u8 8) u72 72),(R (R Z7542 u88 88) u110 110),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),Z5854,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6584 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7051 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z576,(R (R Z4890 u8 8) u72 72),Z7709,Z576⟩,⟨(R u90 Z1531 90),(R Z6083 u44 44),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2632 113),(R Z6690 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7144 u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z753 79),Z5141,(R (R Z7796 u118 118) u122 122),(R u79 Z753 79)⟩,⟨(R u36 Z1834 36),Z6222,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2872,(R Z6796 u88 88),Z2872,Z2872⟩,⟨Z3759,Z7251,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4044 u8 8) u72 72),Z7441,(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R Z5416 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2217,Z6494,Z2217,Z2217⟩,⟨Z3186,Z6906,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4796 u8 8) u22 22) u72 72),(R (R (R Z7560 u44 44) u88 88) u122 122),(R u15 Z315 15)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5942,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u49 Z2510 49),(R Z6610 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z7077 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R Z4916 u76 76),(R Z7730 u118 118),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6132,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2680,(R Z6717 u88 88),Z2680,Z2680⟩,⟨Z3620,(R Z7164 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5189,(R (R Z7822 u104 104) u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6256,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u49 Z2914 49),Z6815,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3817,(R Z7272 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4734 u8 8) u72 72) u76 76),(R (R Z7479 u44 44) u110 110),(R u65 Z116 65)⟩,⟨(R Z1123 u88 88),Z5692,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6535,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3233 63),Z6986,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4831 u8 8) u72 72),(R Z7611 u122 122),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5995,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2533 113),(R (R Z6640 u104 104) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R (R Z7094 u88 88) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z696,(R Z5029 u76 76),(R Z7754 u44 44),Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6743 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,(R Z7186 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u90 Z908 90),Z5243,(R (R Z7842 u118 118) u122 122),(R u90 Z908 90)⟩,⟨Z2029,(R Z6296 u88 88),Z2029,Z2029⟩,⟨(R Z2989 u26 26),(R Z6843 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3861,(R Z7290 u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3974 u8 8) u72 72) u76 76),(R Z7357 u44 44),(R u1 Z8 1)⟩,⟨Z969,(R Z5320 u22 22),Z969,Z969⟩,⟨Z2125,(R (R Z6374 u88 88) u104 104),Z2125,Z2125⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6869 u44 44),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4760 u8 8) u72 72),(R (R Z7527 u88 88) u110 110),(R u1 Z195 1)⟩,⟨(R Z1180 u88 88),Z5831,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R Z6564 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R (R Z7030 u44 44) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4878 u8 8) u72 72),(R Z7693 u110 110),(R Z507 u76 76)⟩,⟨Z1496,(R Z6046 u88 88),Z1496,Z1496⟩,⟨Z2594,(R (R Z6673 u44 44) u110 110),Z2594,Z2594⟩,⟨Z3517,(R Z7127 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z741 15),Z5072,(R Z7779 u104 104),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),Z6204,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6774 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R Z7225 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4008 u8 8) u72 72),(R (R Z7393 u110 110) u118 118),Z35⟩,⟨(R u92 Z1005 92),(R Z5399 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2156,Z6408,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z6887 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4781 u8 8) u72 72),(R (R (R Z7547 u44 44) u88 88) u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u90 Z1268 90),Z5864,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6588 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),Z7057,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4894 u8 8) u72 72),(R Z7715 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1535,(R Z6095 u118 118),Z1535,Z1535⟩,⟨(R u113 Z2636 113),(R (R Z6698 u110 110) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R Z7151 u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),Z5168,(R (R Z7801 u104 104) u118 118),(R u15 Z759 15)⟩,⟨Z1871,(R Z6227 u118 118),Z1871,Z1871⟩,⟨Z2878,(R Z6800 u88 88),Z2878,Z2878⟩,⟨Z3763,(R Z7255 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4270 u22 22),(R Z7451 u118 118),(R u65 Z67 65)⟩,⟨Z1058,Z5453,Z1058,Z1058⟩,⟨Z2236,(R Z6508 u104 104),Z2236,Z2236⟩,⟨Z3195,(R Z6915 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4801 u8 8) u72 72),(R (R Z7564 u88 88) u118 118),(R u79 Z341 79)⟩,⟨Z1355,Z5963,Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z6618,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R Z7081 u122 122),Z3373,Z3373⟩⟩,⟨⟨Z669,(R (R Z4921 u22 22) u76 76),(R Z7737 u110 110),Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6143 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2688,(R Z6727 u110 110),Z2688,Z2688⟩,⟨Z3639,(R (R Z7168 u110 110) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5196 u22 22),(R (R (R Z7826 u44 44) u104 104) u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6268 u104 104),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u49 Z2930 49),Z6830,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3829,(R (R Z7276 u104 104) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4739 u8 8) u72 72) u76 76),(R (R Z7496 u44 44) u88 88),(R u65 Z127 65)⟩,⟨(R Z1127 u118 118),Z5729,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2300,Z6540,Z2300,Z2300⟩,⟨(R u63 Z3242 63),(R Z6991 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4837 u8 8) u72 72),(R Z7615 u104 104),(R u65 Z450 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z6002 u104 104),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u113 Z2540 113),(R (R Z6646 u104 104) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,Z7099,Z3454,Z3454⟩⟩,⟨⟨Z708,(R Z5034 u76 76),(R (R Z7759 u44 44) u110 110),Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6167 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6747 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3689,(R Z7195 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z926,Z5265,(R (R Z7846 u44 44) u118 118),Z926⟩,⟨(R u36 Z2047 36),(R Z6322 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3023 63),(R Z6847 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3866,(R Z7310 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3980 u8 8) u72 72),(R Z7363 u104 104),(R u1 Z18 1)⟩,⟨Z974,(R Z5341 u22 22),Z974,Z974⟩,⟨Z2134,(R Z6380 u88 88),Z2134,Z2134⟩,⟨Z3105,(R Z6873 u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4765 u8 8) u72 72),(R (R Z7532 u88 88) u104 104),(R u1 Z206 1)⟩,⟨Z1191,Z5835,Z1191,Z1191⟩,⟨Z2367,Z6570,Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R Z7035 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4882 u8 8) u72 72),(R Z7698 u104 104),(R u15 Z531 15)⟩,⟨Z1503,Z6062,Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z6679 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7131,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),Z5095,(R Z7788 u44 44),(R u79 Z745 79)⟩,⟨(R u36 Z1819 36),Z6210,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2846 127),(R Z6779 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3742,(R Z7241 u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u8 8) u72 72),(R Z7403 u88 88),(R u1 Z39 1)⟩,⟨Z1012,(R Z5404 u22 22),Z1012,Z1012⟩,⟨Z2177,Z6420,Z2177,Z2177⟩,⟨(R u127 Z3162 127),(R Z6894 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z4786 u8 8) u22 22) u72 72),(R (R (R Z7551 u88 88) u104 104) u122 122),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5872,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2477 u44 44),(R Z6595 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3299 127),(R Z7066 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4899 u8 8) u72 72),(R Z7721 u118 118),(R u15 Z621 15)⟩,⟨Z1540,Z6106,Z1540,Z1540⟩,⟨(R u36 Z2655 36),(R Z6703 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3602,(R Z7155 u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z765 15),Z5173,(R Z7812 u110 110),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),Z6234,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2884,(R (R Z6804 u88 88) u118 118),Z2884,Z2884⟩,⟨Z3771,(R Z7261 u110 110),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4327,(R Z7461 u104 104),(R u65 Z71 65)⟩,⟨Z1071,Z5605,Z1071,Z1071⟩,⟨Z2241,Z6521,Z2241,Z2241⟩,⟨Z3200,(R (R Z6954 u44 44) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4807 u8 8) u72 72),Z7585,(R Z349 u72 72)⟩,⟨(R Z1366 u28 28),(R Z5974 u88 88),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2525 113),(R Z6627 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7086 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z678,(R Z4962 u76 76),(R Z7743 u44 44),Z678⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨(R Z2696 u100 100),Z6731,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3656,(R (R Z7172 u118 118) u122 122),Z3656,Z3656⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5202 u22 22),(R (R Z7830 u104 104) u118 118),(R (R Z886 u22 22) u26 26)⟩,⟨Z2002,(R Z6278 u110 110),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6834 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3842,(R Z7282 u122 122),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4745 u8 8) u72 72) u76 76),(R Z7512 u88 88),Z139⟩,⟨Z1133,Z5749,Z1133,Z1133⟩,⟨Z2339,Z6547,Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z7005 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z463,(R (R Z4847 u8 8) u72 72),(R Z7622 u122 122),Z463⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R (R Z6652 u104 104) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7103 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R Z719 u110 110),(R Z5047 u76 76),(R Z7763 u110 110),(R Z719 u110 110)⟩,⟨(R u102 Z1755 102),Z6174,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2764,Z6754,Z2764,Z2764⟩,⟨Z3696,(R Z7204 u88 88),Z3696,Z3696⟩⟩,⟨⟨Z938,Z5289,(R (R Z7850 u110 110) u122 122),Z938⟩,⟨Z2095,Z6338,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6853,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3876,(R Z7317 u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3987 u8 8) u22 22) u72 72),(R (R Z7379 u104 104) u110 110),(R u65 Z22 65)⟩,⟨Z982,(R Z5365 u22 22),Z982,Z982⟩,⟨Z2142,(R (R Z6386 u88 88) u110 110),Z2142,Z2142⟩,⟨(R u92 Z3116 92),(R (R Z6877 u44 44) u122 122),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4769 u8 8) u72 72),(R Z7536 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5845,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R Z2373 u38 38),(R Z6575 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3271 63),Z7043,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4886 u8 8) u72 72),(R Z7703 u118 118),(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6075 u104 104),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),(R (R Z6684 u44 44) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R Z7136 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),Z5131,(R (R Z7792 u110 110) u118 118),(R u79 Z749 79)⟩,⟨(R u36 Z1825 36),(R Z6216 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2852 127),Z6790,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3747,(R Z7246 u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4034 u8 8) u72 72),(R Z7408 u88 88),(R u1 Z43 1)⟩,⟨Z1037,(R Z5411 u22 22),Z1037,Z1037⟩,⟨(R (R Z2188 u110 110) u122 122),Z6440,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u127 Z3166 127),Z6898,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4792 u8 8) u22 22) u72 72),(R (R Z7556 u88 88) u122 122),(R u102 Z293 102)⟩,⟨(R u90 Z1320 90),Z5915,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6602 u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4903 u8 8) u72 72),(R (R Z7726 u44 44) u122 122),(R u79 Z645 79)⟩,⟨(R u90 Z1544 90),(R Z6116 u88 88),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u36 Z2666 36),(R (R Z6711 u118 118) u122 122),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3616,(R Z7159 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z794 79),Z5182,(R (R Z7818 u44 44) u104 104),(R u79 Z794 79)⟩,⟨(R u102 Z1901 102),Z6250,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6811 u104 104),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3810,(R Z7265 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4642,(R (R Z7470 u104 104) u110 110),(R u1 Z92 1)⟩,⟨Z1107,Z5659,Z1107,Z1107⟩,⟨Z2280,(R Z6526 u118 118),Z2280,Z2280⟩,⟨(R (R Z3226 u110 110) u122 122),(R (R Z6958 u88 88) u122 122),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4811 u8 8) u72 72),(R Z7595 u118 118),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5990,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2529 113),(R Z6632 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R (R Z7090 u44 44) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z691,(R Z5007 u76 76),(R (R Z7750 u104 104) u110 110),Z691⟩,⟨(R u92 Z1645 92),(R Z6154 u110 110),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2700,Z6738,Z2700,Z2700⟩,⟨Z3666,(R Z7181 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u90 Z901 90),(R Z5207 u22 22),(R (R Z7836 u44 44) u122 122),(R u90 Z901 90)⟩,⟨(R Z2024 u104 104),(R Z6286 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,(R Z6838 u122 122),Z2977,Z2977⟩,⟨Z3849,(R (R Z7286 u44 44) u122 122),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4749 u8 8) u72 72) u76 76),(R (R Z7518 u88 88) u110 110),(R Z162 u8 8)⟩,⟨Z1153,Z5820,Z1153,Z1153⟩,⟨(R Z2344 u110 110),(R Z6554 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3254 127),(R (R Z7018 u104 104) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4853 u8 8) u72 72),(R Z7627 u110 110),(R Z484 u26 26)⟩,⟨Z1471,Z6018,Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6658 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,Z7119,Z3489,Z3489⟩⟩,⟨⟨(R Z723 u110 110),(R Z5053 u76 76),(R Z7767 u122 122),(R Z723 u110 110)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6759 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3703,(R (R Z7208 u88 88) u104 104),Z3703,Z3703⟩⟩,⟨⟨Z948,Z5302,Z948,Z948⟩,⟨Z2108,(R Z6352 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6859 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3881,Z7343,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R Z7352 u122 122),(R u1 Z5 1)⟩,⟨Z965,(R Z5314 u22 22),Z965,Z965⟩,⟨Z2115,(R Z6368 u88 88),Z2115,Z2115⟩,⟨Z3073,(R Z6866 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4755 u8 8) u72 72),(R (R Z7524 u88 88) u104 104),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1176 u88 88),Z5828,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,(R Z6561 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R Z7026 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z503,(R (R Z4858 u8 8) u72 72),Z7688,Z503⟩,⟨Z1493,Z6034,Z1493,Z1493⟩,⟨(R u113 Z2571 113),(R Z6670 u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3498,(R Z7124 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z734 15),Z5062,(R Z7775 u122 122),(R u15 Z734 15)⟩,⟨Z1810,Z6198,Z1810,Z1810⟩,⟨(R u63 Z2814 63),(R Z6765 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R (R Z7213 u88 88) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4000 u8 8) u72 72),(R (R Z7388 u44 44) u110 110),(R u65 Z29 65)⟩,⟨Z999,(R Z5372 u22 22),Z999,Z999⟩,⟨Z2153,(R (R Z6396 u88 88) u118 118),Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R Z6882 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4777 u8 8) u72 72),(R Z7543 u88 88),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),Z5859,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6585 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7052 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4891 u8 8) u72 72),(R Z7712 u104 104),(R Z587 u44 44)⟩,⟨(R u90 Z1532 90),(R Z6087 u110 110),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),(R Z6691 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R Z7145 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),Z5144,(R (R Z7798 u44 44) u104 104),(R u79 Z754 79)⟩,⟨(R u36 Z1837 36),Z6223,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2874,(R Z6797 u88 88),Z2874,Z2874⟩,⟨Z3760,(R Z7252 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4046 u8 8) u72 72),(R Z7446 u104 104),(R u65 Z64 65)⟩,⟨Z1051,Z5436,Z1051,Z1051⟩,⟨Z2218,Z6495,Z2218,Z2218⟩,⟨Z3188,Z6908,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4797 u8 8) u22 22) u72 72),(R (R Z7561 u88 88) u110 110),(R u15 Z318 15)⟩,⟨(R u90 Z1331 90),Z5959,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2511 49),(R Z6611 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z7078 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z658 79),(R Z4917 u76 76),(R Z7731 u122 122),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,Z6720,Z2682,Z2682⟩,⟨Z3632,(R (R Z7165 u44 44) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5190,(R (R (R Z7823 u44 44) u104 104) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6260,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R Z6816 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,(R (R Z7273 u44 44) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4735 u8 8) u22 22) u72 72) u76 76),(R (R Z7484 u110 110) u118 118),(R u65 Z117 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5701,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6536,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3235 63),(R Z6987 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4832 u8 8) u72 72),(R Z7612 u104 104),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5996,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2534 113),(R Z6642 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,Z7096,Z3437,Z3437⟩⟩,⟨⟨Z697,(R Z5031 u76 76),(R Z7755 u110 110),Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6163 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6744 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,(R Z7187 u122 122),Z3684,Z3684⟩⟩,⟨⟨Z913,Z5246,(R (R Z7843 u44 44) u110 110),Z913⟩,⟨(R u36 Z2035 36),Z6310,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2990 u26 26),(R Z6844 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3862,(R Z7291 u122 122),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3975 u8 8) u72 72) u76 76),(R Z7358 u110 110),(R u1 Z12 1)⟩,⟨Z970,(R Z5321 u22 22),Z970,Z970⟩,⟨Z2130,(R (R Z6375 u88 88) u104 104),Z2130,Z2130⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6870 u110 110),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4761 u8 8) u72 72),(R Z7528 u88 88),(R u1 Z199 1)⟩,⟨Z1181,Z5832,Z1181,Z1181⟩,⟨Z2360,(R Z6566 u122 122),Z2360,Z2360⟩,⟨Z3264,(R Z7031 u110 110),Z3264,Z3264⟩⟩,⟨⟨Z512,(R (R Z4879 u8 8) u72 72),Z7694,Z512⟩,⟨Z1497,(R Z6048 u88 88),Z1497,Z1497⟩,⟨(R u49 Z2595 49),(R (R Z6674 u44 44) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,Z7128,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z742 79),(R Z5085 u22 22),(R (R Z7780 u104 104) u118 118),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z6206 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6775 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3737,(R Z7226 u122 122),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4018 u8 8) u72 72),(R Z7395 u118 118),(R u1 Z36 1)⟩,⟨Z1006,(R Z5400 u22 22),Z1006,Z1006⟩,⟨Z2164,Z6410,Z2164,Z2164⟩,⟨(R u127 Z3152 127),Z6888,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4782 u8 8) u72 72),(R (R (R Z7548 u88 88) u104 104) u110 110),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u90 Z1271 90),Z5865,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6590,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7058,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4896 u8 8) u72 72),(R (R Z7716 u104 104) u118 118),(R (R Z591 u28 28) u44 44)⟩,⟨(R u90 Z1537 90),(R Z6099 u122 122),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2645,(R (R Z6699 u110 110) u122 122),Z2645,Z2645⟩,⟨Z3593,(R Z7152 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z761 15),Z5169,(R (R Z7802 u104 104) u122 122),(R u15 Z761 15)⟩,⟨Z1886,(R Z6230 u122 122),Z1886,Z1886⟩,⟨Z2879,(R (R Z6801 u44 44) u88 88),Z2879,Z2879⟩,⟨Z3764,(R Z7256 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4272 u22 22),(R Z7452 u122 122),(R u65 Z68 65)⟩,⟨Z1063,Z5457,Z1063,Z1063⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨Z3196,(R Z6948 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4802 u8 8) u72 72),(R (R Z7565 u88 88) u122 122),(R u79 Z343 79)⟩,⟨Z1356,Z5966,Z1356,Z1356⟩,⟨(R u49 Z2518 49),Z6619,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z7082 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z671,(R Z4936 u76 76),Z7738,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2691,Z6728,Z2691,Z2691⟩,⟨Z3641,(R (R Z7169 u110 110) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5197 u22 22),(R (R Z7827 u104 104) u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z6270,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6831,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,(R (R Z7277 u104 104) u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4740 u8 8) u72 72) u76 76),(R Z7498 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5731,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2318,(R Z6542 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z6994 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4838 u8 8) u72 72),(R (R Z7616 u104 104) u118 118),(R u65 Z452 65)⟩,⟨Z1447,(R Z6003 u104 104),Z1447,Z1447⟩,⟨Z2541,(R (R Z6647 u104 104) u118 118),Z2541,Z2541⟩,⟨Z3456,(R Z7100 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z711,(R Z5035 u76 76),(R Z7760 u44 44),Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6168 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6748,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3690,(R Z7200 u118 118),Z3690,Z3690⟩⟩,⟨⟨Z934,Z5266,(R (R Z7847 u44 44) u122 122),Z934⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6330 u44 44),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u63 Z3024 63),(R Z6849 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3868,(R (R Z7313 u88 88) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3982 u8 8) u72 72),(R Z7365 u44 44),(R u65 Z19 65)⟩,⟨Z976,(R Z5349 u22 22),Z976,Z976⟩,⟨Z2135,(R (R Z6382 u44 44) u88 88),Z2135,Z2135⟩,⟨(R u92 Z3106 92),(R (R Z6874 u44 44) u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4766 u8 8) u72 72),(R Z7533 u88 88),(R u1 Z207 1)⟩,⟨Z1200,Z5836,Z1200,Z1200⟩,⟨(R Z2369 u38 38),Z6571,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3268 63),(R (R Z7036 u118 118) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4883 u8 8) u72 72),(R Z7700 u44 44),(R u79 Z550 79)⟩,⟨Z1504,Z6063,Z1504,Z1504⟩,⟨(R u49 Z2607 49),(R Z6680 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3542,(R Z7132 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),Z5101,(R (R Z7789 u44 44) u118 118),(R u79 Z746 79)⟩,⟨(R u36 Z1821 36),Z6211,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2847 127),Z6783,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3743,(R Z7243 u44 44),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4026 u8 8) u72 72),(R (R Z7404 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u92 Z1016 92),(R Z5405 u22 22),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6430 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u127 Z3163 127),Z6895,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4787 u8 8) u22 22) u72 72),(R (R Z7553 u88 88) u110 110),(R u102 Z282 102)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5887,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2478,(R Z6596 u118 118),Z2478,Z2478⟩,⟨(R u127 Z3300 127),(R Z7067 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4900 u8 8) u72 72),(R (R Z7723 u44 44) u110 110),(R u15 Z622 15)⟩,⟨Z1541,Z6108,Z1541,Z1541⟩,⟨(R u36 Z2657 36),(R Z6704 u118 118),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3613,(R (R Z7156 u104 104) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),Z5174,(R (R Z7813 u110 110) u118 118),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R Z6238 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6805 u88 88) u122 122),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3773,Z7262,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z87,Z4543,(R Z7464 u110 110),Z87⟩,⟨Z1072,Z5640,Z1072,Z1072⟩,⟨Z2269,Z6522,Z2269,Z2269⟩,⟨Z3201,(R (R Z6955 u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨Z406,(R (R Z4808 u8 8) u72 72),(R Z7590 u104 104),Z406⟩,⟨(R u92 Z1369 92),Z5978,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2526 113),(R Z6628 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R Z7087 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z688,(R Z4986 u76 76),(R Z7746 u118 118),Z688⟩,⟨(R Z1629 u28 28),(R Z6150 u44 44),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2697 u100 100),(R Z6734 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3660,(R Z7174 u88 88),Z3660,Z3660⟩⟩,⟨⟨(R Z887 u22 22),(R Z5204 u22 22),(R (R Z7831 u104 104) u122 122),(R Z887 u22 22)⟩,⟨Z2015,(R Z6280 u110 110),Z2015,Z2015⟩,⟨(R Z2961 u122 122),(R Z6835 u110 110),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3845,(R (R Z7283 u44 44) u110 110),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4746 u8 8) u72 72) u76 76),(R Z7513 u88 88),Z141⟩,⟨Z1135,Z5750,Z1135,Z1135⟩,⟨Z2340,Z6548,Z2340,Z2340⟩,⟨(R u127 Z3251 127),(R Z7007 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z472,(R (R Z4848 u8 8) u72 72),(R Z7624 u44 44),Z472⟩,⟨Z1465,(R Z6011 u44 44),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R Z6654 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7104,Z3465,Z3465⟩⟩,⟨⟨(R Z720 u110 110),(R Z5049 u76 76),(R (R Z7764 u110 110) u118 118),(R Z720 u110 110)⟩,⟨(R u102 Z1756 102),Z6176,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2774 u38 38),Z6755,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3697,(R Z7205 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z939,Z5294,(R (R (R Z7851 u110 110) u118 118) u122 122),Z939⟩,⟨Z2104,(R Z6344 u118 118),Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R Z6854 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3878,(R (R Z7319 u88 88) u122 122),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3988 u8 8) u22 22) u72 72),(R Z7380 u104 104),(R u65 Z24 65)⟩,⟨Z983,(R Z5367 u22 22),Z983,Z983⟩,⟨Z2143,(R (R Z6387 u88 88) u110 110),Z2143,Z2143⟩,⟨(R u92 Z3117 92),(R Z6878 u110 110),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4771 u8 8) u72 72),(R (R Z7537 u88 88) u118 118),(R u65 Z226 65)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5846,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨(R Z2374 u38 38),Z6579,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3272 63),(R Z7046 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4887 u8 8) u72 72),(R Z7705 u104 104),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6076 u104 104),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),(R (R Z6686 u44 44) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3555,(R Z7138 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z750 79),Z5134,(R (R Z7793 u110 110) u122 122),(R u79 Z750 79)⟩,⟨(R u36 Z1828 36),(R Z6218 u110 110),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2855,(R Z6791 u118 118),Z2855,Z2855⟩,⟨Z3749,(R Z7247 u122 122),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4036 u8 8) u72 72),(R Z7437 u104 104),(R u1 Z44 1)⟩,⟨Z1038,(R Z5412 u22 22),Z1038,Z1038⟩,⟨Z2189,(R Z6444 u118 118),Z2189,Z2189⟩,⟨Z3175,(R Z6899 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4793 u8 8) u22 22) u72 72),(R (R (R Z7557 u44 44) u88 88) u110 110),(R Z294 u72 72)⟩,⟨(R u90 Z1322 90),Z5918,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6603 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3323,Z7072,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z647 79),(R Z4906 u76 76),(R Z7727 u110 110),(R u79 Z647 79)⟩,⟨(R u90 Z1545 90),Z6128,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u36 Z2667 36),(R (R Z6712 u118 118) u122 122),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3617,(R Z7161 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5183,(R (R Z7819 u104 104) u110 110),(R (R Z810 u72 72) u76 76)⟩,⟨(R u102 Z1905 102),Z6252,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6812,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3813,(R Z7267 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4658,(R Z7471 u104 104),(R u1 Z100 1)⟩,⟨Z1108,Z5660,Z1108,Z1108⟩,⟨(R Z2289 u100 100),(R Z6527 u118 118),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6964 u104 104),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4812 u8 8) u72 72),(R Z7596 u122 122),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5991,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2530 113),(R (R Z6635 u44 44) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R (R Z7091 u88 88) u110 110),Z3420,Z3420⟩⟩,⟨⟨Z692,(R Z5008 u76 76),(R Z7751 u104 104),Z692⟩,⟨(R Z1656 u88 88),(R Z6155 u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2701 49),Z6739,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3668,(R Z7183 u44 44),Z3668,Z3668⟩⟩,⟨⟨Z903,Z5210,(R (R Z7838 u110 110) u118 118),Z903⟩,⟨(R Z2025 u104 104),(R Z6290 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2986,Z6839,Z2986,Z2986⟩,⟨Z3854,(R Z7287 u110 110),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R Z4750 u8 8) u72 72) u76 76),(R Z7519 u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨Z1154,Z5821,Z1154,Z1154⟩,⟨(R Z2345 u110 110),(R Z6555 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3255 127),(R Z7019 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4854 u8 8) u72 72),(R (R Z7629 u110 110) u122 122),(R u90 Z491 90)⟩,⟨Z1478,Z6019,Z1478,Z1478⟩,⟨(R u49 Z2549 49),(R Z6659 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,Z7120,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),(R Z5055 u76 76),(R (R Z7768 u118 118) u122 122),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),Z6190,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6760 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3704,(R Z7209 u88 88),Z3704,Z3704⟩⟩,⟨⟨Z949,Z5307,Z949,Z949⟩,⟨Z2109,(R Z6358 u88 88),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z6862 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3882,Z7345,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3895 u8 8) u72 72),(R Z7355 u104 104),(R u1 Z6 1)⟩,⟨Z966,(R Z5315 u22 22),Z966,Z966⟩,⟨Z2119,(R Z6370 u88 88),Z2119,Z2119⟩,⟨Z3082,(R (R Z6867 u104 104) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4756 u8 8) u72 72),(R Z7525 u88 88),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z5829,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,(R Z6562 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R (R Z7027 u44 44) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4876 u8 8) u72 72),(R Z7690 u104 104),(R u90 Z504 90)⟩,⟨Z1494,Z6038,Z1494,Z1494⟩,⟨(R u113 Z2577 113),(R Z6671 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3500,Z7125,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z735 15),Z5066,(R (R Z7777 u44 44) u104 104),(R u15 Z735 15)⟩,⟨Z1811,Z6199,Z1811,Z1811⟩,⟨(R u63 Z2815 63),Z6769,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3724,(R (R Z7214 u88 88) u122 122),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4002 u8 8) u72 72),(R Z7389 u44 44),(R u65 Z30 65)⟩,⟨Z1000,(R Z5393 u22 22),Z1000,Z1000⟩,⟨Z2154,(R (R Z6398 u88 88) u122 122),Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R (R Z6883 u118 118) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4778 u8 8) u72 72),(R (R Z7545 u88 88) u122 122),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),Z5861,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6586 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7054 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4892 u8 8) u72 72),(R (R Z7713 u44 44) u104 104),(R (R Z588 u28 28) u44 44)⟩,⟨(R u90 Z1533 90),Z6091,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),(R Z6692 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7148 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z757 79),Z5145,(R (R Z7799 u104 104) u110 110),(R u79 Z757 79)⟩,⟨(R (R u36 Z1839 36) u44 44),Z6224,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2875,(R Z6798 u88 88),Z2875,Z2875⟩,⟨Z3761,(R Z7253 u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4048 u8 8) u72 72),(R Z7449 u110 110),(R u65 Z65 65)⟩,⟨Z1052,Z5447,Z1052,Z1052⟩,⟨Z2219,Z6500,Z2219,Z2219⟩,⟨Z3192,(R Z6910 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4798 u8 8) u22 22) u72 72),(R (R (R Z7562 u88 88) u110 110) u118 118),(R u15 Z320 15)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5960,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u49 Z2512 49),(R Z6612 u44 44),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3357,Z7079,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z4918 u76 76),(R Z7734 u104 104),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6136,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,(R Z6724 u104 104),Z2684,Z2684⟩,⟨Z3635,(R (R Z7166 u44 44) u122 122),Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5191,(R (R Z7824 u44 44) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6262,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6817 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,(R (R Z7274 u104 104) u110 110),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4736 u8 8) u72 72) u76 76),(R Z7486 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5704,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6538,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3237 63),Z6989,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4835 u8 8) u72 72),(R (R Z7613 u44 44) u104 104),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5998,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2536 113),(R Z6643 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩,⟨⟨Z702,(R Z5032 u76 76),(R Z7757 u118 118),Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6164 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6745,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7191,Z3686,Z3686⟩⟩,⟨⟨Z917,Z5247,(R (R (R Z7844 u44 44) u110 110) u118 118),Z917⟩,⟨(R u36 Z2036 36),Z6314,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2991 u26 26),Z6845,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3863,(R (R Z7292 u118 118) u122 122),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3976 u8 8) u72 72) u76 76),(R Z7360 u118 118),(R u1 Z14 1)⟩,⟨Z971,(R Z5324 u22 22),Z971,Z971⟩,⟨Z2131,(R (R Z6376 u88 88) u104 104),Z2131,Z2131⟩,⟨(R (R Z3096 u28 28) u44 44),Z6871,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4763 u8 8) u72 72),(R (R Z7529 u88 88) u118 118),(R u1 Z200 1)⟩,⟨Z1187,Z5833,Z1187,Z1187⟩,⟨Z2361,(R Z6567 u122 122),Z2361,Z2361⟩,⟨(R u63 Z3265 63),(R (R Z7032 u110 110) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4880 u8 8) u72 72),(R Z7695 u118 118),(R u15 Z518 15)⟩,⟨Z1499,Z6050,Z1499,Z1499⟩,⟨(R u49 Z2596 49),(R (R Z6675 u44 44) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,Z7129,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z743 79),Z5090,(R (R Z7781 u104 104) u122 122),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z6207 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),Z6776,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,Z7238,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4020 u8 8) u72 72),(R (R Z7397 u118 118) u122 122),(R u1 Z37 1)⟩,⟨(R u92 Z1010 92),(R Z5401 u22 22),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2166,Z6412,Z2166,Z2166⟩,⟨(R u127 Z3153 127),Z6890,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z4783 u8 8) u72 72),(R (R Z7549 u88 88) u104 104),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1274,Z5867,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6591,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7061 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z618,(R (R Z4897 u8 8) u72 72),(R (R Z7717 u104 104) u122 122),Z618⟩,⟨(R u90 Z1538 90),Z6102,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2647,(R (R Z6700 u110 110) u122 122),Z2647,Z2647⟩,⟨Z3595,(R (R Z7153 u44 44) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z762 15),Z5170,(R (R Z7808 u44 44) u110 110),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R Z6231 u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2880,(R (R Z6802 u88 88) u110 110),Z2880,Z2880⟩,⟨Z3765,(R Z7258 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4309 u22 22),(R Z7456 u44 44),(R u65 Z69 65)⟩,⟨Z1064,Z5493,Z1064,Z1064⟩,⟨Z2238,(R Z6514 u44 44),Z2238,Z2238⟩,⟨Z3197,(R Z6950 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4805 u8 8) u72 72),(R (R (R Z7566 u88 88) u118 118) u122 122),(R u79 Z344 79)⟩,⟨Z1361,Z5968,Z1361,Z1361⟩,⟨(R u49 Z2519 49),Z6620,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3376,(R Z7084 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z676,(R (R Z4941 u22 22) u76 76),(R Z7739 u118 118),Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6146,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),(R Z6729 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3642,(R Z7170 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z864,(R Z5200 u22 22),(R (R (R Z7828 u104 104) u110 110) u118 118),Z864⟩,⟨Z1978,Z6272,Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z6832 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,(R Z7279 u110 110),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4743 u8 8) u72 72) u76 76),(R (R Z7499 u88 88) u118 118),(R u65 Z129 65)⟩,⟨Z1129,Z5737,Z1129,Z1129⟩,⟨Z2319,(R Z6543 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z6999 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z455,(R (R Z4841 u8 8) u72 72),(R (R Z7617 u104 104) u122 122),Z455⟩,⟨Z1452,(R Z6004 u104 104),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7101,Z3458,Z3458⟩⟩,⟨⟨Z714,(R Z5037 u76 76),(R (R Z7761 u44 44) u118 118),Z714⟩,⟨Z1712,Z6170,Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z6750 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3692,(R Z7201 u122 122),Z3692,Z3692⟩⟩,⟨⟨Z935,Z5267,(R (R (R Z7848 u44 44) u118 118) u122 122),Z935⟩,⟨Z2083,(R Z6332 u44 44),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6851 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3874,(R (R Z7315 u44 44) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3985 u8 8) u22 22) u72 72),(R Z7369 u122 122),(R u65 Z20 65)⟩,⟨Z977,(R Z5352 u22 22),Z977,Z977⟩,⟨Z2136,(R (R Z6383 u44 44) u88 88),Z2136,Z2136⟩,⟨Z3114,(R Z6875 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4767 u8 8) u72 72),(R (R Z7534 u44 44) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5837,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R Z2370 u38 38),Z6572,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3269 63),(R Z7039 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4884 u8 8) u72 72),(R Z7701 u110 110),(R u79 Z551 79)⟩,⟨Z1510,Z6067,Z1510,Z1510⟩,⟨(R u49 Z2609 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3547,(R Z7133 u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z747 79),Z5124,(R (R Z7790 u44 44) u122 122),(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),(R Z6214 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2849 127),(R Z6786 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3745,(R Z7244 u110 110),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4028 u8 8) u72 72),(R (R Z7406 u44 44) u88 88),(R u1 Z41 1)⟩,⟨(R Z1019 u88 88),(R Z5408 u22 22),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6431 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u127 Z3164 127),(R Z6896 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4788 u8 8) u22 22) u72 72),(R Z7554 u88 88),(R u102 Z283 102)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5890,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2479 u44 44),(R Z6599 u122 122),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R Z7068 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4901 u8 8) u72 72),(R Z7724 u44 44),(R u15 Z633 15)⟩,⟨Z1542,Z6112,Z1542,Z1542⟩,⟨(R u36 Z2664 36),(R Z6707 u122 122),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3614,(R (R Z7157 u104 104) u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z787 79),Z5175,(R (R Z7814 u110 110) u122 122),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),Z6242,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6807,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3774,(R Z7263 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z88,Z4634,(R Z7467 u122 122),Z88⟩,⟨Z1074,Z5651,Z1074,Z1074⟩,⟨Z2271,Z6523,Z2271,Z2271⟩,⟨(R (R (R Z3224 u110 110) u118 118) u122 122),(R Z6956 u88 88),(R (R (R Z3224 u110 110) u118 118) u122 122),(R (R (R Z3224 u110 110) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4809 u8 8) u72 72),(R Z7593 u110 110),(R u1 Z411 1)⟩,⟨(R u92 Z1375 92),Z5979,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2527 113),(R Z6630 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3415,(R (R Z7088 u88 88) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z689,(R Z4991 u76 76),(R Z7748 u104 104),Z689⟩,⟨Z1630,(R Z6151 u44 44),Z1630,Z1630⟩,⟨(R Z2698 u100 100),Z6735,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3661,Z7177,Z3661,Z3661⟩⟩,⟨⟨(R Z888 u26 26),(R Z5205 u22 22),(R (R (R Z7832 u104 104) u118 118) u122 122),(R Z888 u26 26)⟩,⟨Z2016,Z6282,Z2016,Z2016⟩,⟨Z2966,Z6836,Z2966,Z2966⟩,⟨Z3847,(R Z7284 u44 44),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R (R Z4747 u8 8) u72 72) u76 76),(R (R Z7515 u88 88) u104 104),(R u36 Z156 36)⟩,⟨Z1136,Z5751,Z1136,Z1136⟩,⟨(R Z2342 u110 110),(R Z6551 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7016 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4851 u8 8) u72 72),(R (R Z7625 u44 44) u118 118),(R Z480 u26 26)⟩,⟨Z1466,(R Z6012 u44 44),Z1466,Z1466⟩,⟨(R u49 Z2546 49),(R Z6655 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7106 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R Z721 u110 110),(R Z5050 u76 76),(R (R Z7765 u110 110) u122 122),(R Z721 u110 110)⟩,⟨(R u102 Z1757 102),(R Z6178 u88 88),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2775 u22 22),(R Z6757 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3699,(R Z7206 u88 88),Z3699,Z3699⟩⟩,⟨⟨Z940,Z5297,(R (R Z7852 u118 118) u122 122),Z940⟩,⟨Z2105,(R Z6348 u122 122),Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R Z6855 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3879,(R Z7330 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u8 8) u72 72),(R (R Z7381 u104 104) u118 118),(R u65 Z25 65)⟩,⟨Z986,(R Z5368 u22 22),Z986,Z986⟩,⟨Z2144,(R Z6390 u88 88),Z2144,Z2144⟩,⟨(R Z3118 u122 122),(R (R Z6879 u110 110) u118 118),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4772 u8 8) u72 72),(R (R Z7538 u88 88) u122 122),(R u65 Z227 65)⟩,⟨Z1235,Z5849,Z1235,Z1235⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨(R u63 Z3273 63),Z7047,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4888 u8 8) u72 72),(R Z7707 u44 44),(R Z562 u76 76)⟩,⟨(R u90 Z1527 90),Z6079,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2623 113),(R (R Z6687 u44 44) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3561,(R Z7140 u44 44),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z751 79),Z5135,(R Z7794 u118 118),(R u79 Z751 79)⟩,⟨(R u36 Z1830 36),(R Z6219 u110 110),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2859,(R Z6793 u88 88),Z2859,Z2859⟩,⟨Z3756,Z7248,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4038 u8 8) u72 72),(R Z7439 u44 44),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),(R Z5414 u22 22),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6447 u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R Z6900 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z300,(R (R (R Z4794 u8 8) u22 22) u72 72),(R (R Z7558 u44 44) u88 88),Z300⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5935 u44 44),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z2505 u104 104),Z6607,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3324,Z7074,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R Z4909 u76 76),(R (R Z7728 u110 110) u118 118),(R u79 Z648 79)⟩,⟨Z1550,Z6130,Z1550,Z1550⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3618,(R Z7162 u122 122),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5184,(R Z7820 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z6254,Z1923,Z1923⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6813 u44 44),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3814,(R Z7268 u110 110),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4660,(R (R Z7472 u104 104) u118 118),(R u1 Z104 1)⟩,⟨Z1110,Z5662,Z1110,Z1110⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6528 u118 118),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R (R Z3228 u110 110) u118 118) u122 122),(R Z6970 u122 122),(R (R (R Z3228 u110 110) u118 118) u122 122),(R (R (R Z3228 u110 110) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4826 u8 8) u72 72),(R Z7604 u122 122),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5992,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2531 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R Z7092 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z694,(R Z5009 u76 76),(R (R Z7752 u104 104) u118 118),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6156 u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6741 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3670,(R Z7184 u110 110),Z3670,Z3670⟩⟩,⟨⟨(R u90 Z904 90),Z5211,(R (R Z7839 u110 110) u122 122),(R u90 Z904 90)⟩,⟨(R Z2027 u104 104),(R Z6292 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2987 u26 26),(R Z6841 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3858,(R (R Z7288 u110 110) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4751 u8 8) u72 72),(R (R Z7520 u88 88) u118 118),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1167,Z5823,Z1167,Z1167⟩,⟨Z2347,Z6558,Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z492,(R (R Z4855 u8 8) u72 72),(R Z7630 u118 118),Z492⟩,⟨Z1481,(R Z6023 u118 118),Z1481,Z1481⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7121 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z727 15),(R Z5057 u22 22),(R Z7771 u44 44),(R u15 Z727 15)⟩,⟨Z1791,Z6194,Z1791,Z1791⟩,⟨(R (R Z2779 u22 22) u38 38),Z6761,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3706,(R (R Z7210 u44 44) u88 88),Z3706,Z3706⟩⟩,⟨⟨Z950,Z5309,Z950,Z950⟩,⟨Z2110,(R Z6362 u88 88),Z2110,Z2110⟩,⟨(R u127 Z3062 127),(R Z6863 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3883,(R Z7346 u104 104),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3973 u8 8) u72 72) u76 76),Z7356,(R u1 Z7 1)⟩,⟨Z967,(R Z5316 u22 22),Z967,Z967⟩,⟨Z2121,(R Z6371 u88 88),Z2121,Z2121⟩,⟨(R Z3092 u44 44),(R (R Z6868 u104 104) u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z194,(R (R Z4757 u8 8) u72 72),(R (R Z7526 u44 44) u88 88),Z194⟩,⟨(R Z1179 u88 88),Z5830,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,(R Z6563 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R (R Z7029 u44 44) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4877 u8 8) u72 72),(R Z7692 u44 44),(R u90 Z505 90)⟩,⟨Z1495,Z6040,Z1495,Z1495⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6672 u122 122),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3501,(R Z7126 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z737 15),Z5069,(R (R Z7778 u104 104) u110 110),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),Z6200,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6772 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R Z7220 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u8 8) u72 72),(R (R Z7391 u44 44) u122 122),(R u65 Z34 65)⟩,⟨(R u92 Z1004 92),(R Z5398 u22 22),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2155,(R (R Z6399 u88 88) u122 122),Z2155,Z2155⟩,⟨(R u63 Z3140 63),Z6884,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z247,(R (R Z4780 u8 8) u72 72),(R (R Z7546 u88 88) u104 104),Z247⟩,⟨(R u90 Z1267 90),Z5863,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6587 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z7055,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4893 u8 8) u72 72),(R (R Z7714 u104 104) u110 110),(R (R Z589 u28 28) u44 44)⟩,⟨Z1534,Z6092,Z1534,Z1534⟩,⟨(R u113 Z2635 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R Z7150 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z758,Z5147,(R Z7800 u104 104),Z758⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6226 u118 118),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2877,(R (R Z6799 u88 88) u104 104),Z2877,Z2877⟩,⟨Z3762,Z7254,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4090 u76 76),Z7450,(R u65 Z66 65)⟩,⟨Z1053,Z5451,Z1053,Z1053⟩,⟨Z2229,Z6504,Z2229,Z2229⟩,⟨Z3194,(R Z6912 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4800 u8 8) u72 72),(R (R (R Z7563 u88 88) u110 110) u122 122),(R u79 Z340 79)⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z6615 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z7080 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R Z4920 u76 76),(R Z7736 u44 44),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6142 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2686,(R Z6726 u44 44),Z2686,Z2686⟩,⟨Z3637,(R Z7167 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5195 u22 22),(R (R (R Z7825 u44 44) u104 104) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6264,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u49 Z2927 49),Z6829,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3828,(R Z7275 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4738 u8 8) u72 72) u76 76),(R (R Z7494 u88 88) u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5706,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2295,Z6539,Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R Z6990 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4836 u8 8) u72 72),(R (R Z7614 u104 104) u110 110),(R u65 Z447 65)⟩,⟨(R u92 Z1438 92),Z5999,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2538 113),(R Z6644 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩,⟨⟨Z705,(R Z5033 u76 76),(R Z7758 u122 122),Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6166 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6746 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,Z7192,Z3688,Z3688⟩⟩,⟨⟨Z922,Z5257,(R (R (R Z7845 u44 44) u110 110) u122 122),Z922⟩,⟨Z2038,Z6316,Z2038,Z2038⟩,⟨Z3018,(R Z6846 u118 118),Z3018,Z3018⟩,⟨Z3864,Z7296,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u8 8) u72 72),(R Z7361 u122 122),(R u1 Z15 1)⟩,⟨Z973,(R Z5326 u22 22),Z973,Z973⟩,⟨Z2133,(R Z6378 u88 88),Z2133,Z2133⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6872 u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4764 u8 8) u72 72),(R (R Z7530 u88 88) u122 122),(R u1 Z201 1)⟩,⟨Z1189,Z5834,Z1189,Z1189⟩,⟨Z2364,(R Z6568 u122 122),Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R Z7034 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4881 u8 8) u72 72),(R Z7696 u122 122),(R u15 Z519 15)⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨(R u49 Z2597 49),(R (R Z6676 u44 44) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,(R Z7130 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z744 79),Z5091,(R (R Z7787 u44 44) u110 110),(R u79 Z744 79)⟩,⟨Z1817,(R Z6208 u104 104),Z1817,Z1817⟩,⟨(R u127 Z2841 127),(R Z6777 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3741,Z7240,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u8 8) u72 72),(R Z7401 u88 88),(R u1 Z38 1)⟩,⟨(R u92 Z1011 92),(R Z5402 u22 22),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2171,Z6416,Z2171,Z2171⟩,⟨(R u127 Z3154 127),Z6891,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R (R Z7550 u88 88) u104 104) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1287,Z5870,Z1287,Z1287⟩,⟨Z2454,(R Z6594 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z7062,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4898 u8 8) u72 72),(R Z7719 u110 110),(R u15 Z619 15)⟩,⟨(R u90 Z1539 90),Z6104,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2652,(R Z6702 u118 118),Z2652,Z2652⟩,⟨Z3596,(R (R Z7154 u104 104) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z764 15),Z5171,(R (R Z7811 u44 44) u122 122),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R Z6232 u122 122),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2883,(R Z6803 u88 88),Z2883,Z2883⟩,⟨Z3769,(R Z7260 u44 44),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u22 22),(R Z7459 u118 118),(R u65 Z70 65)⟩,⟨Z1070,Z5587,Z1070,Z1070⟩,⟨Z2240,(R Z6516 u44 44),Z2240,Z2240⟩,⟨Z3199,(R (R Z6952 u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4806 u8 8) u72 72),(R Z7581 u104 104),(R u79 Z346 79)⟩,⟨(R Z1364 u28 28),Z5970,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2524 49),(R Z6623 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7085 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z677,(R (R Z4949 u22 22) u76 76),(R Z7740 u122 122),Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6147,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2695,(R Z6730 u122 122),Z2695,Z2695⟩,⟨Z3652,(R Z7171 u122 122),Z3652,Z3652⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5201 u22 22),(R (R (R Z7829 u104 104) u110 110) u122 122),(R (R Z885 u22 22) u26 26)⟩,⟨Z2001,(R Z6276 u44 44),Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z6833,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,(R Z7281 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4744 u8 8) u72 72) u76 76),(R (R Z7500 u88 88) u122 122),(R u65 Z130 65)⟩,⟨Z1130,Z5740,Z1130,Z1130⟩,⟨Z2338,Z6546,Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R Z7002 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z459,(R (R Z4846 u8 8) u72 72),Z7620,Z459⟩,⟨Z1454,Z6007,Z1454,Z1454⟩,⟨(R u49 Z2543 49),(R (R Z6651 u104 104) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7102 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z718,(R Z5041 u76 76),(R (R Z7762 u44 44) u122 122),Z718⟩,⟨(R Z1737 u38 38),Z6172,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,Z6753,Z2755,Z2755⟩,⟨Z3694,(R Z7202 u88 88),Z3694,Z3694⟩⟩,⟨⟨Z937,Z5288,(R (R Z7849 u110 110) u118 118),Z937⟩,⟨Z2084,(R Z6336 u110 110),Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z6852 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3875,(R (R Z7316 u88 88) u110 110),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3986 u8 8) u22 22) u72 72),(R (R Z7378 u44 44) u104 104),(R u65 Z21 65)⟩,⟨Z980,(R Z5360 u22 22),Z980,Z980⟩,⟨Z2141,(R (R Z6384 u44 44) u88 88),Z2141,Z2141⟩,⟨(R u92 Z3115 92),(R (R Z6876 u44 44) u118 118),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4768 u8 8) u22 22) u72 72),(R (R Z7535 u88 88) u110 110),(R u65 Z221 65)⟩,⟨(R Z1204 u22 22),Z5843,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2372 u38 38),(R Z6574 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3270 63),Z7042,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4885 u8 8) u72 72),Z7702,(R u79 Z555 79)⟩,⟨Z1516,Z6068,Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3551,Z7134,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z748 79),Z5126,(R Z7791 u110 110),(R u79 Z748 79)⟩,⟨(R u36 Z1824 36),(R Z6215 u44 44),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2850 127),(R Z6788 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3746,Z7245,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4030 u8 8) u72 72),(R (R Z7407 u88 88) u110 110),(R u1 Z42 1)⟩,⟨Z1023,(R Z5409 u22 22),Z1023,Z1023⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6432 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u127 Z3165 127),(R Z6897 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4791 u8 8) u22 22) u72 72),(R (R Z7555 u88 88) u118 118),(R u102 Z292 102)⟩,⟨(R u90 Z1319 90),(R Z5899 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6600 u122 122),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4902 u8 8) u72 72),(R (R Z7725 u44 44) u118 118),(R u15 Z634 15)⟩,⟨(R u90 Z1543 90),(R Z6114 u88 88),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2665,(R Z6708 u122 122),Z2665,Z2665⟩,⟨Z3615,(R Z7158 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z788 79),Z5177,(R Z7815 u118 118),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),Z6244,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6808,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3794,(R Z7264 u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4636,(R (R Z7469 u44 44) u104 104),(R u1 Z91 1)⟩,⟨Z1075,Z5656,Z1075,Z1075⟩,⟨Z2274,Z6524,Z2274,Z2274⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z6957 u88 88) u118 118),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4810 u8 8) u72 72),Z7594,(R u1 Z414 1)⟩,⟨Z1393,Z5986,Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z6631 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,(R Z7089 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z690,(R Z5001 u76 76),(R (R Z7749 u44 44) u104 104),Z690⟩,⟨(R Z1631 u28 28),(R Z6152 u44 44),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R Z2699 u100 100),Z6737,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3665,Z7178,Z3665,Z3665⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5206 u22 22),(R (R Z7833 u44 44) u110 110),(R (R Z889 u22 22) u26 26)⟩,⟨Z2022,Z6284,Z2022,Z2022⟩,⟨Z2976,(R Z6837 u118 118),Z2976,Z2976⟩,⟨Z3848,(R (R Z7285 u44 44) u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4748 u8 8) u72 72) u76 76),(R (R Z7517 u44 44) u88 88),(R u36 Z161 36)⟩,⟨Z1151,Z5819,Z1151,Z1151⟩,⟨(R Z2343 u110 110),(R Z6552 u44 44),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3253 127),(R (R Z7017 u44 44) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4852 u8 8) u72 72),(R (R Z7626 u44 44) u122 122),(R Z483 u26 26)⟩,⟨Z1470,(R Z6015 u110 110),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6656 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,Z7118,Z3488,Z3488⟩⟩,⟨⟨(R Z722 u110 110),(R Z5051 u76 76),(R Z7766 u118 118),(R Z722 u110 110)⟩,⟨(R Z1762 u100 100),(R Z6180 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6758,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3701,(R Z7207 u88 88),Z3701,Z3701⟩⟩,⟨⟨Z941,Z5299,Z941,Z941⟩,⟨Z2107,(R Z6350 u88 88),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R Z6858 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3880,(R Z7331 u122 122),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3992 u8 8) u72 72),(R (R Z7382 u104 104) u122 122),(R u65 Z26 65)⟩,⟨Z989,(R Z5370 u22 22),Z989,Z989⟩,⟨Z2145,(R (R Z6394 u88 88) u118 118),Z2145,Z2145⟩,⟨(R u63 Z3125 63),(R (R Z6880 u110 110) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4773 u8 8) u72 72),(R (R Z7539 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1248,Z5853,Z1248,Z1248⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6583 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7048 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z567,(R (R Z4889 u8 8) u72 72),(R Z7708 u110 110),Z567⟩,⟨Z1528,(R Z6082 u44 44),Z1528,Z1528⟩,⟨(R u113 Z2624 113),(R (R Z6688 u44 44) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z7143 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z752 79),Z5137,(R Z7795 u122 122),(R u79 Z752 79)⟩,⟨(R u36 Z1831 36),(R Z6220 u110 110),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2871,(R Z6795 u88 88),Z2871,Z2871⟩,⟨Z3758,(R Z7250 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4042 u8 8) u72 72),(R Z7440 u110 110),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R Z5415 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2214 u44 44),(R Z6448 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,(R Z6903 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4795 u8 8) u22 22) u72 72),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u15 Z314 15)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5939 u110 110),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2509 49),Z6608,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z7075 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z4910 u76 76),(R (R Z7729 u110 110) u122 122),(R u79 Z656 79)⟩,⟨Z1553,Z6131,Z1553,Z1553⟩,⟨Z2678,Z6714,Z2678,Z2678⟩,⟨Z3619,(R (R Z7163 u44 44) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5186,(R (R Z7821 u104 104) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),Z6255,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2912,(R Z6814 u110 110),Z2912,Z2912⟩,⟨Z3816,(R Z7271 u122 122),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4733 u8 8) u72 72) u76 76),(R (R Z7473 u104 104) u122 122),(R u65 Z115 65)⟩,⟨Z1119,Z5683,Z1119,Z1119⟩,⟨(R Z2291 u76 76),(R Z6532 u122 122),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R (R Z3229 u110 110) u118 118) u122 122),(R Z6985 u104 104),(R (R (R Z3229 u110 110) u118 118) u122 122),(R (R (R Z3229 u110 110) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4827 u8 8) u72 72),(R Z7608 u110 110),(R u65 Z434 65)⟩,⟨(R u92 Z1429 92),Z5994,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2532 113),(R (R Z6639 u104 104) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3433,(R (R Z7093 u88 88) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z695,(R Z5011 u76 76),(R (R Z7753 u104 104) u122 122),Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6159,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6742,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,Z7185,Z3680,Z3680⟩⟩,⟨⟨(R u90 Z905 90),Z5218,(R Z7840 u118 118),(R u90 Z905 90)⟩,⟨(R Z2028 u104 104),(R Z6294 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2988 u26 26),Z6842,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3860,(R (R Z7289 u110 110) u122 122),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z4752 u8 8) u22 22) u72 72),(R (R Z7521 u88 88) u122 122),(R (R Z190 u72 72) u100 100)⟩,⟨Z1168,Z5824,Z1168,Z1168⟩,⟨Z2349,Z6559,Z2349,Z2349⟩,⟨(R u127 Z3257 127),(R (R Z7021 u104 104) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4856 u8 8) u72 72),(R Z7631 u122 122),(R u90 Z495 90)⟩,⟨Z1482,(R Z6027 u122 122),Z1482,Z1482⟩,⟨(R u49 Z2551 49),Z6664,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),Z5058,(R Z7772 u110 110),(R u15 Z730 15)⟩,⟨Z1808,Z6195,Z1808,Z1808⟩,⟨Z2806,(R Z6762 u118 118),Z2806,Z2806⟩,⟨Z3716,(R (R Z7211 u88 88) u110 110),Z3716,Z3716⟩⟩,⟨⟨Z960,Z5311,Z960,Z960⟩,⟨Z2112,(R Z6363 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R (R Z6864 u44 44) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3884,(R Z7348 u44 44),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32752 ok32752)
