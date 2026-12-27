import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s15845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954858784151896110) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 909830483788398640) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1135030266232471708) (lf 3522871)) (node (node (lf 5167489035) (lf 12819152934) (lf 5167489035) (lf 5167489035)) (node (lf 516155) (lf 115462680232016) (lf 516155) (lf 516155)) (lf 16577781959) (lf 3539325)) (node (node (lf 1237127) (lf 114358336749576) (lf 1237127) (lf 1237127)) (lf 12249052440094493458444) (lf 7718199347) (lf 1080966176089964602)) (node (node (lf 6509830173) (lf 882796790993436708) (lf 6509830173) (lf 6509830173)) (lf 134705007206611) (lf 2056383) (lf 1080949680529866780))) (node (node (node (lf 7158066364012550996100) (lf 131948912115776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920815357025861650) (lf 1044949469739221040) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1153045214564942032) (lf 3342667)) (node (node (lf 13892968591) (lf 909834889686761540) (lf 13892968591) (lf 13892968591)) (lf 1663171) (lf 16108036324) (lf 107212853313564)) (node (node (lf 10537361555) (lf 1044912086343516172) (lf 10537361555) (lf 10537361555)) (lf 8781650092016033906830) (lf 139104664576213) (lf 138549404860488)) (node (node (lf 1315106069458231330) (lf 891820483057057828) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 1794139) (lf 17249050849) (lf 1008908577555300392))) (node (node (node (lf 1105927) (lf 1008922871206674504) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503480342) (lf 7674755365147364638780) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1925351) (lf 3408225)) (node (node (lf 3422740499) (lf 15570821224) (lf 3422740499) (lf 3422740499)) (lf 127008023109831) (lf 138554573144292) (lf 131952334995496)) (node (node (lf 85837127663781805736230924) (lf 7674728317161321299980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 62128917192777) (lf 8389615707) (lf 1008926176385433690)) (node (node (lf 57727649128487) (lf 765703199339659302) (lf 57727649128487) (lf 57727649128487)) (lf 9224371956382669815962) (lf 3490065) (lf 131948912115752))) (node (node (node (lf 9740205152082650513412) (lf 891817738707189768) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548349) (lf 114362363281476) (lf 1548349) (lf 1548349)) (lf 1908965) (lf 3506545)) (node (node (lf 10537312403) (lf 846751500763267080) (lf 10537312403) (lf 10537312403)) (lf 43435877294091) (lf 16040911055) (lf 95668451344430)) (node (node (lf 188431) (lf 81367081975828) (lf 188431) (lf 188431)) (lf 8043744303020015894674) (lf 16980599029) (lf 6862972507520915324956)) (node (node (lf 8633913991695749628042) (lf 8560199068592405823526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 68725718556749) (lf 3227941) (lf 1008926169741606952)))) (node (node (node (node (lf 1138821) (lf 5100863542) (lf 1138821) (lf 1138821)) (node (lf 62125695688745) (lf 909834881834975280) (lf 62125695688745) (lf 62125695688745)) (lf 778319) (lf 3277117)) (node (node (lf 9887797112474035109892) (lf 12819185706) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564847) (lf 8560280156475442823248) (lf 1564847) (lf 1564847)) (lf 1908841) (lf 3539327)) (node (node (lf 1237141) (lf 120955406614536) (lf 1237141) (lf 1237141)) (lf 100948774286038799349235726) (lf 16443662515) (lf 13086851136)) (node (node (lf 1319069) (lf 1044926379994693668) (lf 1319069) (lf 1319069)) (lf 121510330671253) (lf 9445859000902036996286) (lf 95662343831592))) (node (node (node (lf 2483134469) (lf 8053686336) (lf 2483134469) (lf 2483134469)) (node (lf 1548467) (lf 15570108464) (lf 1548467) (lf 1548467)) (lf 1153045214564843680) (lf 3539277)) (node (node (lf 5436219405) (lf 909835989198389318) (lf 5436219405) (lf 5436219405)) (lf 97926681079912863791333380) (lf 1958123) (lf 963877533110681628)) (node (node (lf 12550627467) (lf 91268860657676) (lf 12550627467) (lf 12550627467)) (lf 62127843434573) (lf 8121147479) (lf 123158389325900)) (node (node (lf 1368103) (lf 1044942872669356068) (lf 1368103) (lf 1368103)) (lf 121510733439179) (lf 3187075) (lf 4832362536))) (node (node (node (lf 10134560903) (lf 1135030259721961544) (lf 10134560903) (lf 10134560903)) (node (lf 67623924949035) (lf 115461338054716) (lf 67623924949035) (lf 67623924949035)) (lf 1990891) (lf 3514795)) (node (node (lf 12013707411) (lf 7674476113383164837896) (lf 12013707411) (lf 12013707411)) (lf 1035945575395639430) (lf 7584211023) (lf 837765199141748782)) (node (node (lf 88521223348365) (lf 7453376395475658784780) (lf 88521223348365) (lf 88521223348365)) (lf 132506252353743) (lf 16980598971) (lf 783712100156768284)) (node (node (lf 57727112224777) (lf 936839987327270950) (lf 57727112224777) (lf 57727112224777)) (lf 68725987057755) (lf 3326229) (lf 116553870311464))) (node (node (node (lf 5033271307) (lf 990896930509520904) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311901) (lf 120959433146436) (lf 68723839311901) (lf 68723839311901)) (lf 1876165) (lf 3252619)) (node (node (lf 10537312389) (lf 9127198728) (lf 10537312389) (lf 10537312389)) (lf 1053962173196812426) (lf 13577380161132323209296) (lf 13086752822)) (node (node (lf 1319055) (lf 9932505108) (lf 1319055) (lf 1319055)) (lf 1744981) (lf 16980549853) (lf 8855274910680699322396)) (node (node (lf 12617859212) (lf 846770192460939306) (lf 12617859212) (lf 12617859212)) (lf 123709890978005) (lf 3162407) (lf 1135030259721961512)))) (node (node (node (node (lf 1138823) (lf 1135009369000837178) (lf 1138823) (lf 1138823)) (node (lf 62126769446953) (lf 1044942872669356080) (lf 62126769446953) (lf 62126769446953)) (lf 1827023) (lf 3440961)) (node (node (lf 1171471) (lf 1564720) (lf 1171471) (lf 1171471)) (node (lf 11806492703664705503264) (lf 127558113624156) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 66527500509225) (lf 89620666974236)) (node (node (lf 1319049) (lf 7674512144379207122956) (lf 1319049) (lf 1319049)) (lf 114912858300615) (lf 16846315699) (lf 119859854393408)) (node (node (lf 303139) (lf 107756703318052) (lf 303139) (lf 303139)) (lf 1098999269653250196) (lf 8658067521) (lf 1008901980485435432))) (node (node (node (lf 4630814725) (lf 1135039055815114816) (lf 4630814725) (lf 4630814725)) (node (lf 16443138197) (lf 115460666966066) (lf 16443138197) (lf 16443138197)) (lf 876647) (lf 3162451)) (node (node (lf 10035389090457404407816) (lf 1098987173548294214) (lf 10035389090457404407816) (lf 10035389090457404407816)) (lf 116561454579844) (lf 16040943819) (lf 10939187240)) (node (node (lf 33537050976269) (lf 909804095509233676) (lf 33537050976269) (lf 33537050976269)) (lf 6510223439) (lf 135805928259798) (lf 1008919577168183374)) (node (node (lf 95668720124038) (lf 13556596772) (lf 95668720124038) (lf 95668720124038)) (lf 121510733373595) (lf 3326211) (lf 123151745286184))) (node (node (node (lf 13355835527) (lf 1080987063388209228) (lf 13355835527) (lf 13355835527)) (node (lf 138001260109995) (lf 7453376426261984362564) (lf 138001260109995) (lf 138001260109995)) (lf 1990819) (lf 3342691)) (node (node (lf 12013756563) (lf 747672307484622856) (lf 12013756563) (lf 12013756563)) (lf 57729796874311) (lf 7449927727) (lf 95668450983982)) (node (node (lf 6936696433977169445004) (lf 111060070252556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 131956429430990) (lf 16846250171) (lf 85767007567900)) (node (node (lf 10994520702000933650442) (lf 6936777503711955402790) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 51133398229021) (lf 3490077) (lf 8053686312))) (node (node (node (lf 11476770955) (lf 12818939916) (lf 11476770955) (lf 11476770955)) (node (lf 16980091067) (lf 114362497499206) (lf 16980091067) (lf 16980091067)) (lf 7047274535) (lf 3539321)) (node (node (lf 14295408773) (lf 7674692286165279014920) (lf 14295408773) (lf 14295408773)) (lf 51132458688581) (lf 16175194321) (lf 138549404860470)) (node (node (lf 1564827) (lf 107762072190996) (lf 1564827) (lf 1564827)) (lf 64327135158341) (lf 974959) (lf 85767007830044)) (node (node (lf 61026049810471) (lf 7674692304856976687146) (lf 61026049810471) (lf 61026049810471)) (lf 139103053766813) (lf 3195179) (lf 837765193303277614)))) (node (node (node (node (lf 1204363) (lf 5100863552) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 936859778536783920) (lf 1466419) (lf 1466419)) (lf 12987084341976450695200) (lf 3547567)) (node (node (lf 11745222795) (lf 891817742196850748) (lf 11745222795) (lf 11745222795)) (lf 614467) (lf 131957033582820) (lf 89620667170844)) (node (node (lf 3959660571) (lf 882782497342259212) (lf 3959660571) (lf 3959660571)) (lf 8781650092566125297862) (lf 66528306159701) (lf 131954482479168)) (node (node (lf 1368227) (lf 134148203610148) (lf 1368227) (lf 1368227)) (lf 999917328870719638) (lf 8657969249) (lf 102258876825640))) (node (node (node (lf 10000375941) (lf 131948912148552) (lf 10000375941) (lf 10000375941)) (node (lf 134153036513428) (lf 8117450201319434911804) (lf 134153036513428) (lf 134153036513428)) (lf 1925349) (lf 3473755)) (node (node (lf 1204243) (lf 990907379560972370) (lf 1204243) (lf 1204243)) (lf 47834058006599) (lf 2072811) (lf 13086752808)) (node (node (lf 85835946946058649289785356) (lf 990868890009862156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 5436448841) (lf 1693423836756623476) (lf 981901280086278228)) (node (node (lf 26940786663461) (lf 1044949469739221028) (lf 26940786663461) (lf 26940786663461)) (lf 9224371956933029675210) (lf 3293453) (lf 5100863528))) (node (node (node (lf 1122313) (lf 860268901815189512) (lf 1122313) (lf 1122313)) (node (lf 9224227824150620029098) (lf 7748542345840383574084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7047258149) (lf 3285391)) (node (node (lf 1243008891726479364) (lf 7674593206973476683784) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 44535120437257) (lf 16175194319) (lf 981880387217866798)) (node (node (lf 8117414155484147122316) (lf 8117504218126684389388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 120410953392339) (lf 68727329235005) (lf 1008892084880736284)) (node (node (lf 12550791339) (lf 7674728331454972461094) (lf 12550791339) (lf 12550791339)) (lf 53332555767837) (lf 3490079) (lf 1080980466318344232))) (node (node (node (lf 13624369291) (lf 12819005460) (lf 13624369291) (lf 13624369291)) (node (lf 2072765) (lf 8560226109981379395658) (lf 2072765) (lf 2072765)) (lf 15638257863) (lf 3391869)) (node (node (lf 1237015) (lf 107761266884616) (lf 1237015) (lf 1237015)) (lf 44535388872717) (lf 1153054011731804368) (lf 102265520750650)) (node (node (lf 8191210140627507527822) (lf 120956211920916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 51132995510293) (lf 2105583) (lf 954848888547278876)) (node (node (lf 131403384971431) (lf 936846584397054000) (lf 131403384971431) (lf 131403384971431)) (lf 139103053717661) (lf 3244337) (lf 1008901980485582894))))) (node (node (node (node (node (lf 155659) (lf 1080959575597318190) (lf 155659) (lf 155659)) (node (lf 8781505959233624260750) (lf 936852081955274800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 794719) (lf 3359035)) (node (node (lf 42333143932939) (lf 1044926379995160614) (lf 42333143932939) (lf 42333143932939)) (node (lf 516151) (lf 120960238452816) (lf 516151) (lf 516151)) (lf 16577781927) (lf 3359103)) (node (node (lf 1761431) (lf 8117504215927661133832) (lf 1761431) (lf 1761431)) (lf 12249052440094493409292) (lf 16577896691) (lf 1135009371618508858)) (node (node (lf 532513) (lf 909818389160312868) (lf 532513) (lf 532513)) (lf 134704470319301) (lf 2023663) (lf 9298239962830412316700))) (node (node (node (lf 2483101701) (lf 138546787188800) (lf 2483101701) (lf 2483101701)) (node (lf 12550824083) (lf 1098992666072973360) (lf 12550824083) (lf 12550824083)) (lf 1013431976714698912) (lf 3375437)) (node (node (lf 927837190347636870) (lf 13154902084) (lf 927837190347636870) (lf 927837190347636870)) (lf 1728707) (lf 7449960491) (lf 927831143905607708)) (node (node (lf 10537361547) (lf 747674507178983436) (lf 10537361547) (lf 10537361547)) (lf 1712209) (lf 16980549875) (lf 116561319460940)) (node (node (lf 10773348921001831055364) (lf 909834881834975268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 51133398278219) (lf 17248952545) (lf 1080966172666970152))) (node (node (node (lf 2617319431) (lf 1080980466318344264) (lf 2617319431) (lf 2617319431)) (node (lf 1531963) (lf 111063291478076) (lf 1531963) (lf 1531963)) (lf 1990887) (lf 3440993)) (node (node (lf 5570453523) (lf 16376127604) (lf 5570453523) (lf 5570453523)) (lf 1035945575865442498) (lf 1957999) (lf 10939727912)) (node (node (lf 86322065875085) (lf 107761535320076) (lf 86322065875085) (lf 86322065875085)) (lf 6510223433) (lf 8389615675) (lf 1135026963804553306)) (node (node (lf 57727112241161) (lf 801731996492890150) (lf 57727112241161) (lf 57727112241161)) (lf 1810525) (lf 3522833) (lf 8053653544))) (node (node (node (lf 9195012228) (lf 909832137216704520) (lf 9195012228) (lf 9195012228)) (node (lf 35738222026781) (lf 8117504248913009967172) (lf 35738222026781) (lf 35738222026781)) (lf 16443580645) (lf 3539313)) (node (node (lf 1220755) (lf 882780298319101960) (lf 1220755) (lf 1220755)) (lf 99740291233317385788735498) (lf 16040911023) (lf 1135002774548742190)) (node (node (lf 86441664369572614215221262) (lf 9932406804) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8929188018558074372242) (lf 16980599005) (lf 837755296490635292)) (node (node (lf 1548459) (lf 114360350015526) (lf 1548459) (lf 1548459)) (lf 51132995575837) (lf 3260709) (lf 119854821228584)))) (node (node (node (node (lf 1204357) (lf 102259413745722) (lf 1204357) (lf 1204357)) (node (lf 4362477615) (lf 936856480001851440) (lf 4362477615) (lf 4362477615)) (lf 1843423) (lf 3350935)) (node (node (lf 10537246859) (lf 103360468844592) (lf 10537246859) (lf 10537246859)) (node (lf 11806492703664705601584) (lf 120960372670546) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 66528037642313) (lf 95668450910254)) (node (node (lf 1237129) (lf 127552476479496) (lf 1237129) (lf 1237129)) (lf 100949364644900102929465358) (lf 16577880275) (lf 113262784528448)) (node (node (lf 15100813469) (lf 882798990016725028) (lf 15100813469) (lf 15100813469)) (lf 990909030104334484) (lf 8658067577) (lf 95662612267048))) (node (node (node (lf 4630618117) (lf 1080980466318344256) (lf 4630618117) (lf 4630618117)) (node (lf 1466517) (lf 16375513136) (lf 1466517) (lf 1466517)) (lf 843877) (lf 3359055)) (node (node (lf 5436219401) (lf 945864786217418822) (lf 5436219401) (lf 5436219401)) (lf 97926681115941660810297348) (lf 2056427) (lf 1008913529384468508)) (node (node (lf 14698373275) (lf 8560036924712169029644) (lf 14698373275) (lf 14698373275)) (lf 5436465229) (lf 8121147447) (lf 138549404860492)) (node (node (lf 30239724216359) (lf 1098986069003108388) (lf 30239724216359) (lf 30239724216359)) (lf 138003542139091) (lf 3219847) (lf 5100797992))) (node (node (node (lf 11208302727) (lf 1008919572671742028) (lf 11208302727) (lf 11208302727)) (node (lf 94905178124558541550665754) (lf 120958896275516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925315) (lf 3539297)) (node (node (lf 14161191059) (lf 76974940848136) (lf 14161191059) (lf 14161191059)) (lf 44535120453701) (lf 7584210991) (lf 95668450885678)) (node (node (lf 121506840682645) (lf 7674737324360576057356) (lf 121506840682645) (lf 121506840682645)) (lf 15034097870) (lf 16846315739) (lf 837755296490520604)) (node (node (lf 57727649128457) (lf 11140464678) (lf 57727649128457) (lf 57727649128457)) (lf 53332555816989) (lf 3375389) (lf 119852807847976))) (node (node (node (lf 5033517067) (lf 1098983321566609416) (lf 5033517067) (lf 5033517067)) (node (lf 1423205656064114716) (lf 127556503011396) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16443547845) (lf 3424633)) (node (node (lf 1286293) (lf 990866690986606600) (lf 1286293) (lf 1286293)) (lf 44535388921925) (lf 13577380161132323209264) (lf 113260637044790)) (node (node (lf 1564833) (lf 1098959680723877908) (lf 1564833) (lf 1564833)) (lf 51132995625029) (lf 16980353213) (lf 85766739329052)) (node (node (lf 1433647) (lf 936842186350526506) (lf 1433647) (lf 1433647)) (lf 139103322218715) (lf 3211559) (lf 131949449314344)))) (node (node (node (node (lf 1204359) (lf 9298113878533520130106) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 1098986069003108400) (lf 7583703081) (lf 7583703081)) (lf 1843297) (lf 3473729)) (node (node (lf 385039) (lf 127556167467056) (lf 385039) (lf 385039)) (node (lf 1597507) (lf 134155183489116) (lf 1597507) (lf 1597507)) (lf 108807456308923179341512744) (lf 783715955829489692)) (node (node (lf 87970997764232) (lf 81373255860236) (lf 87970997764232) (lf 87970997764232)) (lf 114912858300559) (lf 16309182643) (lf 123156241842240)) (node (node (lf 319523) (lf 111055640854564) (lf 319523) (lf 319523)) (lf 12618104422856248672278) (lf 8658034801) (lf 1080959575597105192))) (node (node (node (lf 9463472261) (lf 113254932774984) (lf 9463472261) (lf 9463472261)) (node (lf 1548437) (lf 7453367414664683094076) (lf 1548437) (lf 1548437)) (lf 942187) (lf 3490135)) (node (node (lf 10035389090458612383756) (lf 13557555274) (lf 10035389090458612383756) (lf 10035389090458612383756)) (lf 125357547602052) (lf 16846250187) (lf 102265520603176)) (node (node (lf 51129237020685) (lf 936825693676109836) (lf 51129237020685) (lf 51129237020685)) (lf 7583965263) (lf 66528440393833) (lf 1080977171206242382)) (node (node (lf 126455515504802) (lf 990902974870536228) (lf 126455515504802) (lf 126455515504802)) (lf 138003407855819) (lf 3482023) (lf 131948912050216))) (node (node (node (lf 11208417415) (lf 131949449314380) (lf 11208417415) (lf 11208417415)) (node (lf 138001260109979) (lf 108864805060676) (lf 138001260109979) (lf 138001260109979)) (lf 8929278100447367282850) (lf 3178857)) (node (node (lf 14161240211) (lf 936823494652755976) (lf 14161240211) (lf 14161240211)) (lf 44535120453641) (lf 7449731119) (lf 927837191689322542)) (node (node (lf 8117288054694580748428) (lf 8117477196528920117260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16107962577) (lf 16846119099) (lf 954848888546983964)) (node (node (lf 10994736881380318601250) (lf 7674692302657953431590) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 68725718605853) (lf 3522845) (lf 138546787221544))) (node (node (node (lf 13624254603) (lf 860280997248581652) (lf 13624254603) (lf 13624254603)) (node (lf 12685107357) (lf 127556637229126) (lf 12685107357) (lf 12685107357)) (lf 7449927751) (lf 3187075)) (node (node (lf 1745045) (lf 103363220307976) (lf 1745045) (lf 1745045)) (lf 42336231399437) (lf 17248952553) (lf 102265520652346)) (node (node (lf 1826971) (lf 111060607123476) (lf 1826971) (lf 1826971)) (lf 46734814781461) (lf 115457138689183988937637950) (lf 954848888547246108)) (node (node (lf 91277957943850287122169870) (lf 107763548586026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 139103322218709) (lf 3260715) (lf 95662343979054)))) (node (node (node (node (lf 1335435) (lf 113254932742208) (lf 1335435) (lf 1335435)) (node (lf 32439284424723) (lf 990902974870536240) (lf 32439284424723) (lf 32439284424723)) (lf 106390194929471084095471648) (lf 3293509)) (node (node (lf 13892706443) (lf 945860937725395004) (lf 13892706443) (lf 13892706443)) (lf 680003) (lf 131957033582820) (lf 107212853215260)) (node (node (lf 6107144219) (lf 909804095509135372) (lf 6107144219) (lf 6107144219)) (lf 8191291231262545068174) (lf 68727597867109) (lf 13087211584)) (node (node (lf 1400995) (lf 882803388063301668) (lf 1400995) (lf 1400995)) (lf 1108007568553951382) (lf 8657969217) (lf 102259413696552))) (node (node (node (lf 13221601413) (lf 8053686344) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 7674737350748855124028) (lf 30239992635415) (lf 30239992635415)) (lf 1990885) (lf 3539291)) (node (node (lf 1812111379) (lf 1044950575089516626) (lf 1812111379) (lf 1812111379)) (lf 43435608825863) (lf 1974501) (lf 13086818344)) (node (node (lf 85837127537679366701088780) (lf 103363488743436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 62128917192781) (lf 1693423836756623464) (lf 1008922877850550356)) (node (node (lf 22542605918217) (lf 14093533220) (lf 22542605918217) (lf 22542605918217)) (lf 8191345281055680184474) (lf 3326221) (lf 113254932742184))) (node (node (node (lf 4899020807) (lf 860280996443275272) (lf 4899020807) (lf 4899020807)) (node (lf 9224227824150620029082) (lf 111063828348996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7852564549) (lf 3375473)) (node (node (lf 1243039678052057092) (lf 91268592222216) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 57729259970569) (lf 16175194287) (lf 1008901984982138926)) (node (node (lf 8117414157133615890572) (lf 8560226075896518934540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 133605092925651) (lf 14020102025499227619420) (lf 1080949679992406044)) (node (node (lf 11745452171) (lf 107763280150566) (lf 11745452171) (lf 11745452171)) (lf 68725987057741) (lf 3522847) (lf 116556286296104))) (node (node (node (lf 13624500363) (lf 107764957872164) (lf 13624500363) (lf 13624500363)) (node (lf 16980091037) (lf 120959835799626) (lf 16980091037) (lf 16980091037)) (lf 15638257831) (lf 3416479)) (node (node (lf 5838659603) (lf 108860778528776) (lf 5838659603) (lf 5838659603)) (lf 51132727140365) (lf 1990771) (lf 927843788759089210)) (node (node (lf 1318945) (lf 127553281785876) (lf 1318945) (lf 1318945)) (lf 64327672045589) (lf 2105535) (lf 1134992876326453276)) (node (node (lf 855780147877691534) (lf 11945787440) (lf 855780147877691534) (lf 855780147877691534)) (lf 1135030266232520916) (lf 3162419) (lf 1080959575597252654))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855392014166615818286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622121) (lf 12616958000) (lf 35737416622121) (lf 35737416622121)) (lf 778331) (lf 3506491)) (node (node (lf 5167489029) (lf 882810541734133802) (lf 5167489029) (lf 5167489029)) (node (lf 516143) (lf 127557308317776) (lf 516143) (lf 516143)) (lf 15503777959) (lf 3383707)) (node (node (lf 14429642899) (lf 8560226073697495678984) (lf 14429642899) (lf 14429642899)) (lf 1695823) (lf 16846332147) (lf 13086818368)) (node (node (lf 794657) (lf 936839987327189028) (lf 794657) (lf 794657)) (lf 134704470319253) (lf 2023615) (lf 837765192095219752))) (node (node (node (lf 4630585349) (lf 123151745384512) (lf 4630585349) (lf 4630585349)) (node (lf 16308986035) (lf 1098993765584617520) (lf 16308986035) (lf 16308986035)) (lf 1153045214564941984) (lf 3391821)) (node (node (lf 3288440841) (lf 1044942878508122180) (lf 3288440841) (lf 3288440841)) (lf 1613893) (lf 8255266859) (lf 927848736091652124)) (node (node (lf 12550643867) (lf 7231871351402665394188) (lf 12550643867) (lf 12550643867)) (lf 44535523156041) (lf 16980549845) (lf 119859854393420)) (node (node (lf 10773348921001831055364) (lf 936856480001851428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 104576584825608357357961290) (lf 141304157569248) (lf 102262634922024))) (node (node (node (lf 4764803079) (lf 1135023662652096584) (lf 4764803079) (lf 4764803079)) (node (lf 33539064487979) (lf 114361826410556) (lf 33539064487979) (lf 33539064487979)) (lf 1892547) (lf 3473761)) (node (node (lf 10134659219) (lf 1099005865245966440) (lf 10134659219) (lf 10134659219)) (lf 963883583311200390) (lf 7584211051) (lf 138549404860456)) (node (node (lf 121506572230805) (lf 8117450174931155845132) (lf 121506572230805) (lf 121506572230805)) (lf 7583965257) (lf 8255135803) (lf 1080987066810892384)) (node (node (lf 26940786647049) (lf 846767993437683750) (lf 26940786647049) (lf 26940786647049)) (lf 53332555817045) (lf 3277077) (lf 138546787188776))) (node (node (node (lf 1138699) (lf 945860934235734024) (lf 1138699) (lf 1138699)) (node (lf 68723839311931) (lf 8560226106682844512324) (lf 68723839311931) (lf 68723839311931)) (lf 15638241477) (lf 3277173)) (node (node (lf 14295408787) (lf 909801896485978120) (lf 14295408787) (lf 14295408787)) (lf 1053962173398212802) (lf 16040714415) (lf 102265520603190)) (node (node (lf 1319067) (lf 747678905225494548) (lf 1319067) (lf 1319067)) (lf 8929206032956583854226) (lf 17249050869) (lf 837755297430192156)) (node (node (lf 1400973) (lf 8560226090190170095654) (lf 1400973) (lf 1400973)) (lf 68725718556701) (lf 3309861) (lf 1135026961187029032)))) (node (node (node (node (lf 1335429) (lf 954865381221597242) (lf 1335429) (lf 1335429)) (node (lf 7583703087) (lf 13153894448) (lf 7583703087) (lf 7583703087)) (lf 1827035) (lf 3375425)) (node (node (lf 10537246853) (lf 107764957872176) (lf 10537246853) (lf 10537246853)) (node (lf 11806492703664705601568) (lf 127557442535506) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 66528037642281) (lf 102265520676922)) (node (node (lf 1319061) (lf 134149546344456) (lf 1319061) (lf 1319061)) (lf 100949364644900102929432590) (lf 16577880243) (lf 116561319460928)) (node (node (lf 1843361) (lf 97859890708516) (lf 1843361) (lf 1843361)) (lf 1098999269653364884) (lf 8658067569) (lf 927837185984806952))) (node (node (node (lf 2483200005) (lf 1135023662652096576) (lf 2483200005) (lf 2483200005)) (node (lf 2007219) (lf 1044956066809086000) (lf 2007219) (lf 2007219)) (lf 876645) (lf 3457359)) (node (node (lf 10035244966473235529736) (lf 13289119814) (lf 10035244966473235529736) (lf 10035244966473235529736)) (lf 97926681115943859833552900) (lf 1925323) (lf 1134996726765027356)) (node (node (lf 8043618171440365453450) (lf 93467883945996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 62127843434569) (lf 16577880279) (lf 954876383787122766)) (node (node (lf 56628540153895) (lf 13288128548) (lf 56628540153895) (lf 56628540153895)) (lf 121510733439131) (lf 3285391) (lf 113254932676648))) (node (node (node (lf 13355786375) (lf 1008922871206674508) (lf 13355786375) (lf 13355786375)) (node (lf 94905178124558541550600218) (lf 127555966140476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1925283) (lf 3162467)) (node (node (lf 12013723795) (lf 8117197971152999383048) (lf 12013723795) (lf 12013723795)) (lf 57729259987013) (lf 7449960527) (lf 107214061174830)) (node (node (lf 121506840682637) (lf 108861046964236) (lf 121506840682637) (lf 121506840682637)) (lf 16107839694) (lf 16846315707) (lf 85766202261532)) (node (node (lf 10920940892388331929636) (lf 1044926379994775590) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 51133398294605) (lf 3391773) (lf 123151745384488))) (node (node (node (lf 9597722763) (lf 882810539720867852) (lf 9597722763) (lf 9597722763)) (node (lf 1548475) (lf 134153572876356) (lf 1548475) (lf 1548475)) (lf 1892455) (lf 3449251)) (node (node (lf 14295474325) (lf 97865662087176) (lf 14295474325) (lf 14295474325)) (lf 51132727140427) (lf 13577380161132323012656) (lf 116561319460918)) (node (node (lf 1269911) (lf 97866467393556) (lf 1269911) (lf 1269911)) (lf 64327672045651) (lf 9445872513900345000124) (lf 954848888547180572)) (node (node (lf 26941189349415) (lf 11408900138) (lf 26941189349415) (lf 26941189349415)) (lf 123709890977949) (lf 3424553) (lf 1135039055815114792)))) (node (node (node (node (lf 1335431) (lf 9298167921729048674362) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 13288128560) (lf 7583834161) (lf 7583834161)) (lf 12987084341976450695248) (lf 3506497)) (node (node (lf 647183) (lf 891817741525762098) (lf 647183) (lf 647183)) (node (lf 565315) (lf 134155988795496) (lf 565315) (lf 565315)) (lf 108807751456828358694338600) (lf 89620667088924)) (node (node (lf 1269787) (lf 747674506507878412) (lf 1269787) (lf 1269787)) (lf 131405666967751) (lf 9224480056519836713138) (lf 123158389325888)) (node (node (lf 352291) (lf 114354578391076) (lf 352291) (lf 352291)) (lf 135804116164807) (lf 8658034785) (lf 95665565057064))) (node (node (node (lf 10000343173) (lf 116553870311496) (lf 10000343173) (lf 10000343173)) (node (lf 2007229) (lf 7674728343549600366652) (lf 2007229) (lf 2007229)) (lf 106994141370981130044981282) (lf 3359067)) (node (node (lf 10035389090458612383752) (lf 14966980688) (lf 10035389090458612383752) (lf 10035389090458612383752)) (lf 1026937276495052932) (lf 15772246187) (lf 4295295011)) (node (node (lf 51131384569877) (lf 945832893065068556) (lf 51131384569877) (lf 51131384569877)) (lf 53331750395977) (lf 70926621122665) (lf 1135020366734786638)) (node (node (lf 1035923583015338118) (lf 1044946171204288548) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 120410684874907) (lf 3211529) (lf 8053588008))) (node (node (node (lf 13355901063) (lf 9298167936022699835476) (lf 13355901063) (lf 13355901063)) (node (lf 138001260044443) (lf 8117459212916736180292) (lf 138001260044443) (lf 138001260044443)) (lf 7852597349) (lf 3211625)) (node (node (lf 14161436819) (lf 9127100424) (lf 14161436819) (lf 14161436819)) (lf 57729259986953) (lf 16175194347) (lf 954858789453594670)) (node (node (lf 8117414157133615939732) (lf 8560199054298754662412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 50033618231379) (lf 9298289549712696230074) (lf 963856087935942684)) (node (node (lf 10994736874783047434250) (lf 103365233573926) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 53332555767885) (lf 3359007) (lf 113257751363624))) (node (node (node (lf 13624270987) (lf 105013292957716) (lf 13624270987) (lf 13624270987)) (node (lf 16980091067) (lf 114362765934666) (lf 16980091067) (lf 16980091067)) (lf 16040927463) (lf 3219847)) (node (node (lf 10537312389) (lf 8560136001704948105224) (lf 10537312389) (lf 10537312389)) (lf 51132458688525) (lf 16175145169) (lf 107214866481210)) (node (node (lf 1237135) (lf 114359142055956) (lf 1237135) (lf 1237135)) (lf 64327135158293) (lf 2105595) (lf 1008892084880998428)) (node (node (lf 91277957943850287122137102) (lf 114360618450986) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 123709890928797) (lf 3326251) (lf 95662612414510)))) (node (node (node (node (lf 1597579) (lf 116553870278720) (lf 1597579) (lf 1597579)) (node (lf 63225878470707) (lf 13959299120) (lf 63225878470707) (lf 63225878470707)) (lf 12987084341976450596896) (lf 3342661)) (node (node (lf 11745222791) (lf 12819333180) (lf 11745222791) (lf 11745222791)) (lf 1614019) (lf 15638249700) (lf 107212853280796)) (node (node (lf 6107127827) (lf 936825693676011532) (lf 6107127827) (lf 6107127827)) (lf 8781650092566125297806) (lf 68727597867093) (lf 138549404860480)) (node (node (lf 1466531) (lf 936852081955274788) (lf 1466531) (lf 1466531)) (lf 1108007568553853078) (lf 8657838145) (lf 102259682132008))) (node (node (node (lf 13221666949) (lf 138546787221576) (lf 13221666949) (lf 13221666949)) (node (lf 65424633258023) (lf 108864268189756) (lf 65424633258023) (lf 65424633258023)) (lf 1876163) (lf 3318163)) (node (node (lf 3422724115) (lf 1098993770618060882) (lf 3422724115) (lf 3422724115)) (lf 98531217785703672605851654) (lf 2072817) (lf 10939367464)) (node (node (lf 85837127663781805736280084) (lf 7305793435686459179020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 6510223437) (lf 2056315) (lf 1080980471888609364)) (node (node (lf 57727112241189) (lf 14764703780) (lf 57727112241189) (lf 57727112241189)) (lf 9224371956933029675162) (lf 3408145) (lf 119852807815208))) (node (node (node (lf 4899020805) (lf 860285394489851912) (lf 4899020805) (lf 4899020805)) (node (lf 9224227824150619963546) (lf 8117477227315245695044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852564517) (lf 3457393)) (node (node (lf 10182981046450943836164) (lf 8560036922513145774088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57729796874249) (lf 16040943823) (lf 1080959579020197934)) (node (node (lf 270351) (lf 120955675049996) (lf 270351) (lf 270351)) (lf 133605361377491) (lf 14020102025499227422780) (lf 85769960357916)) (node (node (lf 15772016811) (lf 8560172046994641551398) (lf 15772016811) (lf 15772016811)) (lf 53332555702301) (lf 3178789) (lf 1135023662652096552))) (node (node (node (lf 7453250302387237781643) (lf 1564708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564735) (lf 127556905664586) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 3473789)) (node (node (lf 5838921751) (lf 7674755336560062316552) (lf 5838921751) (lf 5838921751)) (lf 51132458639373) (lf 7852679251) (lf 954870335869190202)) (node (node (lf 270365) (lf 134150351650836) (lf 270365) (lf 270365)) (lf 64327135043605) (lf 2056439) (lf 8265096193911231774748)) (node (node (lf 1071961176664260774) (lf 882808885621522480) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1135030266232520860) (lf 3277107) (lf 95665565204526))))) (node (node (node (node (node (lf 1106053) (lf 5100798006) (lf 1106053) (lf 1106053)) (node (lf 3288719401) (lf 1044938474622779440) (lf 3288719401) (lf 3288719401)) (lf 778327) (lf 3522875)) (node (node (lf 5167620109) (lf 891817740988891178) (lf 5167620109) (lf 5167620109)) (node (lf 1564859) (lf 134154378182736) (lf 1564859) (lf 1564859)) (lf 9076870068535266164902) (lf 3506559)) (node (node (lf 14429642887) (lf 115457848393736) (lf 14429642887) (lf 14429642887)) (lf 44535523139655) (lf 16443662547) (lf 10939367488)) (node (node (lf 6510092321) (lf 11140382756) (lf 6510092321) (lf 6510092321)) (lf 134705007206597) (lf 1958079) (lf 95661806960680))) (node (node (node (lf 1409392645) (lf 131948912148544) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376418857106) (lf 14764703792) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 9445746397716005126304) (lf 3457357)) (node (node (lf 5435924489) (lf 1098986074036666436) (lf 5435924489) (lf 5435924489)) (lf 46734412161093) (lf 7181262891) (lf 954870333855924252)) (node (node (lf 14698127515) (lf 7674593209172499939340) (lf 14698127515) (lf 14698127515)) (lf 53331750412365) (lf 1135041812513980628) (lf 123156241842252)) (node (node (lf 1315106069256880132) (lf 13153894436) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 104576584825608357357895706) (lf 3162371) (lf 1135009369000722472))) (node (node (node (lf 9597689991) (lf 1080987063388209224) (lf 9597689991) (lf 9597689991)) (node (lf 32439015923739) (lf 8560226102284798001212) (lf 32439015923739) (lf 32439015923739)) (lf 1892515) (lf 3490145)) (node (node (lf 10403094675) (lf 7231754255613330292744) (lf 10403094675) (lf 10403094675)) (lf 1035941177349128326) (lf 7584211047) (lf 95668450803758)) (node (node (lf 121506572230797) (lf 8560172032700990390284) (lf 121506572230797) (lf 121506572230797)) (lf 7584096337) (lf 16980599003) (lf 1135030262339436640)) (node (node (lf 57727649128485) (lf 909818389160394790) (lf 57727649128485) (lf 57727649128485)) (lf 53332555817037) (lf 3293461) (lf 113254932774952))) (node (node (node (lf 2885787659) (lf 12818907144) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860061) (lf 115461874925636) (lf 68723570860061) (lf 68723570860061)) (lf 2007269) (lf 3309941)) (node (node (lf 10537312403) (lf 936823494652854280) (lf 10537312403) (lf 10537312403)) (lf 1053955576127045770) (lf 1974385) (lf 10939269174)) (node (node (lf 1319063) (lf 936830091722620948) (lf 1319063) (lf 1319063)) (lf 8929206034056095482002) (lf 17249050845) (lf 7822257242551085383708)) (node (node (lf 1548429) (lf 127554489745446) (lf 1548429) (lf 1548429)) (lf 68725718491165) (lf 3326245) (lf 123153356161064)))) (node (node (node (node (lf 1597573) (lf 1080966172667019322) (lf 1597573) (lf 1597573)) (node (lf 4362477609) (lf 990899676335603760) (lf 4362477609) (lf 4362477609)) (lf 1827031) (lf 3408193)) (node (node (lf 85771370446980) (lf 115461539381296) (lf 85771370446980) (lf 85771370446980)) (node (lf 96718788228421268288176160) (lf 134154512400466) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 62129453998121) (lf 13086752803)) (node (node (lf 1220745) (lf 7231790286609372577804) (lf 1220745) (lf 1220745)) (lf 100949364644899552838074382) (lf 16846315731) (lf 117660831105088)) (node (node (lf 1335331) (lf 103358119936036) (lf 1335331) (lf 1335331)) (lf 1098995421161226388) (lf 8658067553) (lf 954858784151683112))) (node (node (node (lf 4630683653) (lf 131949449314368) (lf 4630683653) (lf 4630683653)) (node (lf 16443220147) (lf 107764085456946) (lf 16443220147) (lf 16443220147)) (lf 942181) (lf 3490127)) (node (node (lf 10035389081661311385608) (lf 990900782491205702) (lf 10035389081661311385608) (lf 10035389081661311385608)) (lf 125358554259650) (lf 1925291) (lf 95668450738216)) (node (node (lf 1286173) (lf 882782497342357516) (lf 1286173) (lf 1286173)) (lf 5436465225) (lf 16577781975) (lf 981897979403911246)) (node (node (lf 88859811084653856798556166) (lf 936859778536783908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 138003542139083) (lf 3293443) (lf 116553870213160))) (node (node (node (lf 11208351879) (lf 1135023662652096588) (lf 11208351879) (lf 11208351879)) (node (lf 102816351084699) (lf 134153036005436) (lf 102816351084699) (lf 102816351084699)) (lf 1990851) (lf 3309923)) (node (node (lf 14161207443) (lf 81372987424776) (lf 14161207443) (lf 14161207443)) (lf 40136939708425) (lf 7449960495) (lf 95668450951214)) (node (node (lf 121506572181645) (lf 7674755338759085572108) (lf 121506572181645) (lf 121506572181645)) (lf 131956429430990) (lf 16846250203) (lf 85766739132444)) (node (node (lf 1400875) (lf 1098969576328527910) (lf 1400875) (lf 1400875)) (lf 68725718605901) (lf 3473693) (lf 131948912148520))) (node (node (node (lf 10403029131) (lf 891817738975625228) (lf 10403029131) (lf 10403029131)) (node (lf 12685107357) (lf 9003056050843736145988) (lf 12685107357) (lf 12685107357)) (lf 7047274567) (lf 3506553)) (node (node (lf 1220741) (lf 7305757404690416893960) (lf 1220741) (lf 1220741)) (lf 44535388921869) (lf 16175194345) (lf 131952334995510)) (node (node (lf 1269903) (lf 103364025614356) (lf 1269903) (lf 1269903)) (lf 51132995624981) (lf 1056879) (lf 1080949679992602652)) (node (node (lf 25841409253391) (lf 6936777505910978658346) (lf 25841409253391) (lf 25841409253391)) (lf 121510733455517) (lf 3162411) (lf 138546787581992)))) (node (node (node (node (lf 1597575) (lf 9298239979323086733370) (lf 1597575) (lf 1597575)) (node (lf 11216124835161333678120) (lf 990900775847247920) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 12986944728738600452128) (lf 3522881)) (node (node (lf 5301985295) (lf 12819251250) (lf 5301985295) (lf 5301985295)) (lf 581699) (lf 131957033582820) (lf 837759151358033948)) (node (node (lf 1946378251) (lf 76969035464716) (lf 1946378251) (lf 1946378251)) (lf 114912858267791) (lf 2007157) (lf 131952334995520)) (node (node (lf 417827) (lf 393252) (lf 417827) (lf 417827)) (lf 1108007568553951430) (lf 8658034753) (lf 1135002771930857512))) (node (node (node (lf 13221568645) (lf 123151745384520) (lf 13221568645) (lf 13221568645)) (node (lf 2007189) (lf 107764756545596) (lf 2007189) (lf 2007189)) (lf 1892581) (lf 3391835)) (node (node (lf 10035389090458612367368) (lf 14094426194) (lf 10035389090458612367368) (lf 10035389090458612367368)) (lf 1630279) (lf 1974507) (lf 10939269160)) (node (node (lf 51131384569869) (lf 9395634188) (lf 51131384569869) (lf 51131384569869)) (lf 62127843418185) (lf 13872528070710259515496) (lf 963886881576763476)) (node (node (lf 126455045701766) (lf 13959299108) (lf 126455045701766) (lf 126455045701766)) (lf 138003407790235) (lf 3293449) (lf 138546787123240))) (node (node (node (lf 13356032135) (lf 108864469721158) (lf 13356032135) (lf 13356032135)) (node (lf 7010609527555859234970) (lf 7674755369545411149892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7047258181) (lf 3342697)) (node (node (lf 1220629) (lf 1044909887320260616) (lf 1220629) (lf 1220629)) (lf 57729796874309) (lf 16175194343) (lf 954870335063883822)) (node (node (lf 8117414157133615939724) (lf 114358605185036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 102158438020455122562727954) (lf 2072701) (lf 981870486713860124)) (node (node (lf 10994736881380117200906) (lf 7453367402570055188518) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 68725987057749) (lf 3473695) (lf 1008922871206674472))) (node (node (node (lf 11476885643) (lf 891817739512496148) (lf 11476885643) (lf 11476885643)) (node (lf 1548445) (lf 8117504252211544850506) (lf 1548445) (lf 1548445)) (lf 16577798375) (lf 3375485)) (node (node (lf 14295474325) (lf 7674728314962298044424) (lf 14295474325) (lf 14295474325)) (lf 51132727140421) (lf 17248952529) (lf 102265520717882)) (node (node (lf 1564823) (lf 115458653700116) (lf 1564823) (lf 1564823)) (lf 64327672045637) (lf 2105591) (lf 1134992876326420508)) (node (node (lf 96218744414351) (lf 846774590507466800) (lf 96218744414351) (lf 96218744414351)) (lf 139103322218653) (lf 3359023) (lf 954858784151830574)))) (node (node (node (node (lf 1335443) (lf 123151745351744) (lf 1335443) (lf 1335443)) (node (lf 11289920815357227327522) (lf 990906273405468720) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 141302345474257) (lf 3162439)) (node (node (lf 13892706439) (lf 891820491177246788) (lf 13892706439) (lf 13892706439)) (lf 1630403) (lf 16108036326) (lf 89620667269148)) (node (node (lf 6107389979) (lf 9395535884) (lf 6107389979) (lf 6107389979)) (lf 8781650092566125265038) (lf 13724936101522781798484) (lf 138551552344128)) (node (node (lf 1315073083908046852) (lf 12616957988) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 9076798001593970114710) (lf 17249050865) (lf 954865381221548072))) (node (node (node (lf 882786900221427845) (lf 1008919572671742024) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 65424633258007) (lf 8560181066288524214332) (lf 65424633258007) (lf 65424633258007)) (lf 1876131) (lf 3375457)) (node (node (lf 5570207763) (lf 14765514844) (lf 5570207763) (lf 5570207763)) (lf 98531217821732469624815622) (lf 2072805) (lf 123156241842216)) (node (node (lf 85837127663781805736280076) (lf 7453367388276404027404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7583965261) (lf 8389615723) (lf 1135023667417153620)) (node (node (lf 26940786663433) (lf 15570108452) (lf 26940786663433) (lf 26940786663433)) (lf 9224371956933029609626) (lf 3457297) (lf 123151745351720))) (node (node (node (lf 4899282953) (lf 882810539452432392) (lf 4899282953) (lf 4899282953)) (node (lf 9224227823600260169882) (lf 8560199085085080240196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6778560549) (lf 3482023)) (node (node (lf 1243039678521843716) (lf 93467615510536) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 50033081294923) (lf 16040943791) (lf 1080971124630487086)) (node (node (lf 221199) (lf 127552744914956) (lf 221199) (lf 221199)) (lf 8929206034056162730178) (lf 14020102025498824769596) (lf 1134992876326158364)) (node (node (lf 12550758539) (lf 7674755353052736733222) (lf 12550758539) (lf 12550758539)) (lf 68725987057693) (lf 3195173) (lf 1135024762163740712))) (node (node (node (lf 1155085) (lf 127556167467044) (lf 1155085) (lf 1155085)) (node (lf 532543) (lf 8560280153176907939914) (lf 532543) (lf 532543)) (lf 16040911015) (lf 3506557)) (node (node (lf 1237139) (lf 111059801817096) (lf 1237139) (lf 1237139)) (lf 12249052440094493458500) (lf 7852679219) (lf 1008908582051905594)) (node (node (lf 4362346525) (lf 91262686642212) (lf 4362346525) (lf 4362346525)) (lf 121510330785989) (lf 2056431) (lf 9298113862040845713436)) (node (node (lf 1071961176664260750) (lf 891816085010481200) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1135028616763703452) (lf 3326259) (lf 95662612480046))))))
set_option maxRecDepth 524288 in
private def p15845 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19d60c08ad084ff09fc33a468388162c2233dc02515cd07d614281f48cf30a2457a467384fe2b72334c19115c1199614a8ad48cbf129c56c465d85422b5a32ac40515910a5e14b86548cb300b455c464988ba069a0d2c191034918f601980628c5f116455f419f8322067a148c27f0521074e0ca81d283af06540eb41d5832a0752171c29905c5106e0c18aa4857f100c20d4241852e0afa0d7c2830481064e0c981ae83a306540e84221832e088210fc197043d186613f8a96851b09fc146428b84fe0a2a154c29505510ab614a82ac857b0a5c15e43a7880a0e9a185c40906150e9620283a48b5f18642d746178c32185a303c6190c0d180630c86008b8718642e141638c92058a2e8c6490ba1182e324862e8b8319242e040058c1600122f3c60b0bcd16ee30585ba8bff182c2ff44078c7a101a2dcc63d0b71194632f865c8c5b197c316464f8cf619e231bc67b0c6d189633d86248bb31a142ec45a78d0a169a31ac6850c6918ae342862a8c071a14301464d8cb21992304c6590c1117e633485f8886b19cc21a43938ce60e4a318c6730c6115ce34485728bb71a1c2b945d98d0615ca21ac64d0869175e32884348bab193c21a41638bb2058a2d8c5d702c516be2ed81628b4f17540b140058b620012203c5af00090e4e2d38004871300f41c482b484970a04125424d850209321abc40707250c262048308861f1024187430d88120c3214dc29b06ad10662018418882b100c20a44178806105a581c18716152bfe1438b0495fb102c57f4af983322be254cc29d15312b962078ae495e7066c5814adb850e2bca566c2a315f92b1e0c28ada80d7129c0354ab185422b1a159c18b05652ab61508acc82b70a740ad4aa7853a2ac2329c2890ca5031e14380c687e30fc455341fd851207f2101c28904050c862088320877310341dc42b1853a0ac215ac29d05690abe14e82ae85cb0a84172431b88220c6a18cc41106310c7e208831e86bf0a8c1af425f850e097a12cc28704b1095e1438256836f06640db41b3833206ca1b3c2a306cd0d861518360836306640d842c9853e0b221cfc40f073d0e76207839c8737103c1cd4227833a089a0f0c19b03c10b1e14f82c685870a7c16142c5853e0b12173c2a105cd0ba615082e886cb0a8c1b24397881e0e5a1ccc40f073110962058424878310341e043bd881a0ef21ddc40d07750efe20683be953f0a8454f44238816108a210c40b0841109e2058426807700ec556466d89b613e20ffc1b1036e11fc0ff45ed8cda17b2319c6490c652c3e05e802e961b027404c802085570a541554b0b8806167420c4b0987e610924bbc97706ea0dc44b8497792ee0df4533436385460d8a583c4610939174e30c85d2960b152412c441d8806107226bc47b0939135626b84d508a519ae32185c98cda19aa017c295005e036c2e482aa86c7144c1b14a258246022c0a8496b942625ac1b98a2486c703541b14b03854212d42294b01881606342d0842484b70a1c12d4aff831a10922fac60b0be92bf6065836495f72bdc57cc04b036d2bde241847f0b112bd60ec825895e7152412d4af185460d8a2dbc63d0b6d187e0cc847b036517de30f85f683eb024c0fa425d850e0972577c2870a9209720abc12502ad0806144820095db115c24a4aeb83fa137e27184df08a52ba65748a6b05aa294a574c2db059e29ca573c2db08ae0aaa52ec2fb05f20bbc52e4ae582060e6a571c16502da044a035c19500d6075a30dc63d0c352b8605f802d06ea16b455c45c78c7a171a2e4c61d0c16172256fc44108861552551c485154507ce2658285041a024c0f94add8b220a3256dc4030b320d1c20d41438116050c027802095b301ac0ea4ad783b6077417445fb8ce617ea56ac02505512b4e34285f695a3100c20d813b159f19042e6c67b0b9906d60cc81b4959b01cc1734aa383322a8a565c15f01652b2608d83a6863b1044050831c958f01cc17446758806061c33a841b158b1854323c6490c8d19d60c382908567102c1fa842482b700f4159415982b205940ad41a588b206922dac6750b692b0e019808e958307240d14abf838e068a0d0c19103412af601c808e834f06440d34abb86ea02fc06e4ab988ba069a55bc29b09fa02fc1ab4ab581ba2ace2f185c58cb217122d6c5e30b5a171406d4ab180760aca329c4db040110a620584288aa30a8425a807b05cd031e2a88258818b031c06281788bd3194c2f4431d89ca0c7254dc28903fd052620884e50641050e0a18149011605e40628199011e00840a181491535196e208831c8c3f1a1432d45a98b52187a329c6730ca5189e32f86268bdf19cc2f74aaf820605e232ac46f057916ae2d58654955b11942f845fd8b5a17f22f8c29d056507ee14481fa8bd717ac33a85f0955719cc2f445bf8c8a041e32f85be820b041408380209553040407f8020954f151c09383bc954b024c10580b49547015c0db46778c061a1433b428f84fe0a3a550c4cb067616642028185083616ce32285b30cba13b254fc123024e0ba254ec16902de055a36fc2cd05b623ea0d1c19103450cde19b8719041a1b3219bc21504161b7a196ca9d066e0cb41a0c347106d0cb61a0832d10952a7654e8851068620e254ec339108f0cf44234337866e0cec194883e9537014c0bc4a9980760ad254bc1870519) (q (ReplayFast.packedGroup 6 0x2fc1438b9f044e142445e421f8512187a0d7c1e9095e078207dc4f5092d01165d7804501f6116422b887a81f7229422f887e808b011446040c188821302022c88110fa064402280fb052a00c414b81a30bba17942ef85fb0b6e186c2d5830705b6199433d837d06522bb424985330a6a146421a84c500c222045d5827d10ae21bc43b8887045608cc2528895113215cc12286010442087c06081ae86530a2423681b2860f2e4443342bd84f2130214bc031052a06441438289039206c40d98b9110c62ed4008844110ba078427f885b034e17742d48435094e0a5a022c881175e01144518bab10c1011643e804506d20af40188ba485c318742f381a6857b2ebc44088a708ce149415e81c91722217a15ec88117562ebc44f846f03220a240d085dd0bbe17bc2d485ab092a124c27385930982110425684af036a228444280410cbe0af426583070bed01164408baf10fa0b8402286570bce0682170c289039206cc5c8886310d610dc221885f10ba08dc29388590ad202f44348379005d011602280fa8483119c29381618892130207dcbaf11450116440887d175600c40d185e50c360aac02288b101f608dc43b40fb88ce0dcc1bc88ab115e141c5ca4045910221f401881a30bca186c15482ab0bba16a414a8191051211bc454849309ce2dac1b98379172203ec0208045036a21ac4348437088215a426040fb8b260af412084c9065214a429c866f0c66182c1ab816101f60c2c170840696d7220443e8031034617942db806110f22e4411b886a8bef08345b585f703e92ef610a820d0fed2eee2ac851e977312b45564bb788ce2e562b48526961f0df458748a980622e540d14061808a0182437c1e5176621bc17988a8972b177c2d58b94915b2d640d14863850e0a240d881b300262eb2038c07103c1218616688ac852f2eac14481b103662e4402080110882218443182e7059a0c1414b4bb597560a24236846f036a012c4304bb3850e0a245d8c4b500f607825d7c46911020a242f8800703612eb62218226972f02f45cb483f867a0ce4195883e97570a245d4c48500ae06d2558c4ad15612e9e008808e974b2d640d34ba387522ac25d0c04d05912a66235838715312e7e1438b9d81aa144c1134b9b895a13025ccc02d172f036c55981a4972b0b342378aec972700dc2f84acd8a0e2b325c8c289171f012c0d84b6b89962daa5aac34916a9176614085430bb12c762cd8183042a2c725c6cb2b03452e2e0cd819903f91436288850c9713150c2ae4b6580422c345b24689841a1a225c3c08702fa04fa5c2c46b154d2e0e0c68103084a15dc1ce4b81895e13025bfc1030225045e57d82908107020c08b813e849704642a1824a96fb163c1e482be96b70f1c16f832714ed2c660c2833116b5190e1f3857184ce2c62274c6430c8a1724328853b0ae213a25bdc135026e244a5bcc541157114e62948538819f034c067817896ef0f6c1ee83d50efd09be092826f02a12dd60c583f508452dce143812502f1128627280a1063d07ce0c181f30b362b4c3068290893f127c21b84a0959705f42e085d115952d5e043817d067a2cf4059c5bf01652bbe0928aee81e316640c28b5681cb039407880208b6316c40594b7186b20e6a5b7c34d16cf13945b34b6d8a8215725b5c20d09d92da6316864482af09cc0ab4ab98b1e2ae21ddc2a305420eea5b3c0a104011a06340813e8c0b17443024b198232150c58c813e96cb076c54d4ad781422b5a2ddc5bb0c392cde0c58b3688332a9420c4b63806e0ac25b0c40d024e05e2575c18715d5236648288d3037a23625afc2bf0b7e2cfa31bc6370c812d76147813f0ba218525adc09501652d6659582aa96af132404a85c2962316845884b558b4610a25a9c57f16350386070815095eb168457a4aef83b22bba126c1190499048e090812300412d46081839c849b099c12645b1820e16c2076c18901da2b8c0a8492f927224bc1788930969f14b42c44b4d85be134c185450d8a1a16225a5c5ab0bbd2a7e54f83208c8f1854323841c9673049459c4b49805602225a3cb4705fa0bd45044b47941e0bcc50d4393872617740d34b458126132c2e14b4383b22c6c0b78aee968309a42c8828e967f024c10580b2967b0f7c2c782be967707642ba857904ba05bc58d4b3983b22c6c2bf825c849b150c1264b378b46109a59ac46b05692abe2078aae966716441478b318aba2cbe327860e81d303a407080208cc319842764b2d82be2c72595c5e70c392ca61f58424964f151416f83a6964b025c1864b238aa60f02590c4bb08a52c7e1058093163b0a3c57d80b29637076454d4b198aba1a062e98680962f06ec0564b1582d205d40894ab995720afa565cacb027d2c4e23482ae9623062c1fb8426961712141644b09849a073c54d4b058b360a3a57dc5c10c292bd61fb8adc95d716741478ae7958a0afa570c13f159e0afa331c6170cc51986330841c95bb062c21240498092018a330c6470cc12b6626d8a9a95af139454d4ad588f212724b5c97712d52b4623282ae9593041c2e74abf85e6269255cc55d154b193c3204aa18bea175a024c047009205e22edc1630bb5170e05984ed0b86198a32ac5410ca92a5e26c84f88c97136c0fe46078c0e192a0a1c03902851a261e38aa083ff06640ff468785122baa342c19915f5) (ReplayFast.packedGroup 6 0x7a2415c0f702b119de33b824c900b2ef4415820b10092bbe25484c095db09b412e4ae986a62a12573c4bf08a516fe2df82be95b703541b245fd830a16541a185fc959f05942134803959e200a214cb51062a10a2567c215041a1fca496c00d0036023a494c929014a237c0f688da925324a40f6892c959b253416a895e958f001c5d348039006082c410461d89fe1872070c27701c110661ef84189583119c2604a439276290c1798a368ecb09943b248b9949a28dc16d88f290b3216445c890093cf240453082db1509203e23e82c28edf20c43b78267101d0c96382870b064a1c22258c50913cd05060c0814085cf12c4173455f82fe157a037c06f00da05e2051c0070012028a028c051058d279e4f3838e864f1c5438483270e152aee16d88ca956b05bc12f46778cee2e221aec35d0a2907160e288da95570fa4212447588ea125a26ec4e109b92a9e28b838e94e3089412d4397872e114a2afc3e30b261474134855f165e0a32299c1250a650e5e151829f072d279e0ce82a30a26114a2f5c5eb038e06e44f3435b86b62b924c4c58f07b610524c3ca8514c20b34538441988322e2246ec1c703722372497c1c5137d24160e581bf038a262247dc3e111af0a9c18140198032004c05148d387ba021c4ac48d182ca0ef2450c3df04d22282463c2a707c62512462c8c50396071c46948c59372071448248c1854e0f8c181440d8b3a2b9c20648bd8b32107245dc3eb077d1b7e57486de917329c41678a60914b22940d14435886a0c1a458c0310345037e06f85dc843f00c410f48a5914a1772457c185083a16fe2df80ae8ce709a4339468182361a045b6414187be197c5678140915b0df414d48ab858e02740fd48a991aa26dc16c89a68c0323440e088d68bd3014c0db449391aa06fc4c3447188e218042f484928dbf242c36f88f88bd726fc0e08986832717ac0c948a7831a10a2323c1870c8d22962f7819491432c0c562840c8c8f1674323840c819f033c1b345fd8bfa107244fc04d0a31226e02682c68007037400180888a0310ec21b81b70026089a0a1c19902850dd6280837491332e2c5b24895841a2d12317c0670c5d129601484a491270f245bc488f805a2e5a2fbc4cb0bed03c619980f0911b060c58f468597221a12332c1850cc90a6e22f829a910f00b40d144fb804e13ea0f9c21503e5221604b8b4c910309cc59c487f823e2c9a43dc183167d0aa622f82a883bf00c40ef424b84ce092a43bc27515dd21d60bf8b408cbf060459e46198b421a0a0cac1950cbd10362ce8618870b0e1456643f1881a0fc2154c031055121ce43988750e06098c356487584ca09a434b48738de61c74133869890df117c1bc829a90db1f1c19887cc90d70ea4174486988ea11dc2c4486588ca2e4a430c27310bf07642b9485d87da2cda186c2bf16d20c3242dc18b0845216642c82d905a6294a42cc8fb059623e242bc47d058d2146028817890970ce41a1832f109519ee1a1834506722142337c09506620c22187c09709a60c3a335c66b0cde029c05589368cdf232c05488e88cd7287448080a512ad137626e84528ccb0834049834701662b1a13fc59d04fd0ec603c83b105d10a6e018829a8cb304540b78b088b6b141c1b3406188b2072403085b50bbe2b0232bc031115918ce2348aa68c5f04dc044461f805218ba30ec0c30441180623880430386064a2ddc5bb055117fe205841106950ac601e82b08bfb19ac29d45f3881e10442d4438988d20e222b7c56f057d0ab60188b8d0559179e07b81548b6f001c21b85f08b5b12b417245a9809a0b122c6c3e7067e021c0be858d04d208545968b5c8ae7154c095825c8a732d1c497453580ae2c2a299c27115b50ca627a84c108820ca228cc479058d13ee0988aba898b151c1dc44a582622ad40d34495895a0b9a236c1910cb1118e25a82e8886b2d2c0d141df8052008c463412983be04a412b4375818608841ba81a6885f00b412280bd03ae17cc2f785fd0bba088421781a686eb17ec2ee407180e2079c43842e182fe2d7214dc2e10559074606181d083a7117c01881a683a3140414d4071913a21c443e80411146225c018845f034e17742fd85ef086a0744038887283a309141ba81d303a210cc001822086eb0dd402244358062117c0d385dd0bf617bc02280bd086a0914110843303a607b4448443580e222221bac1ed10e9069611085ff0bad0106020887c81bf2aac0c940418082117c4514041914608ac0208b9f008a21e406f88bb06ea06940dc8892834b00c40d24375845a231206fcb9f01be0da41b9837906fa22f445c84630a122e5206fc357173e0a1c06f84fb09fa089c00580b9002600c402280db0b8a018c2f188650376068a06fc031173e011411480df037219a444740df850e068c0d285e50bc6226c2e3864d01be147c13382690f3109f605c827c86af08b446141a5834a068a194c46101f506961ba80bf0b5906860a78073011d01061158879008200c402281bd034a2e7c45b85e50b8e02fc1b980da808301140de81a110da1774555832910be00cc0388885111a011423881bd03da064c020806286531774555886d008a11c40de8043032601c444281ed111901c61438289095e01c2183c46f09250a5e1438289035d087e0d18b2b05510116440821f00890a5622481e084fb))) (q (q (ReplayFast.packedGroup 6 0x4de09b8023169d04de45f816b0af610940d1889d011222241228581050e08dc461856d09fe192422e85590bc6205432686090a3e0f641354089811200a40f2887081130a241438bb11166068c44e82190082228c02281e5095e21c40f08891001206e40cf85e50b72022445f8389166a08e2044c069026e0bd404441a38466079c438887910fa00b402088a3008a069c01b8867008606ec02281e31112068c44841a7808214644514041808208d41174041845e21f402088970062117c1438289113a0a9413e81a70bca16e405c8889176212bc0f088b300ca0bcc218823710f102e60d385dd0bf617bc033824503ae0dd40358433116e22cc110850707020ea405c8364854b08bc152823700e109f645f887d045e00c422f858102e20bf40d38b2110de179445b88790b720e1431783bf17662222117c87d0082230c117827d047222440528b4f821e219a13ec8c304fa0df4119887884fb117c02088970062069c2f285c7046621e405e80da8463118427a84c0845f21f4438822f03ce2272117c1e51112010444b84ff0062117c32482450bba178c1ba85ef0c9a22dc03588b3095a2ac45d18b4f177622fa020c22b173e22dc02088c30cd221e2020cb9f116e0a94020845f0a2e08c443c827d06e608bc252889c97af17bc2ee81d2834300e40d04b4f86e20ddc45b83a9117d103e2078b4e97ab110c21d849c91bb143411343a7842a0ccc46e4225897e08920aec2df0a8a047c43f83a70c720574316830a97a709b40f44b3f872221ac1c74b35870e2cd205bc26d10bd02c6058815d016d29c613c8aee82ef05ac0bb811285c3164408d83d305c118de1e382df074f0afc31b83a68a9b15345384ae1867a2b8255fc7090e0e00824d7cb3f157e26ba59fc2ef05f2268a56ac4ad05d1125e230849709812b1622b845b15291266223843f0931213e226843f0981112e225843d0981125e2208439092d080e0cd82028ef309dc0d7446588ca2b523b1c349166d1d2e02282870e9606ac3b14431804e04c4044442b8ef2213c1ef884c834707b40d141bf88d22e6a0d1c06701bd064e0df8b3e81bf037c216842b0326075206fc1a301be177421885ef03a9037e06f81a2883b10745628bc889c70a242718588858711e41614bd1870e2f025e7c1890225058621d816084b704ac2a9825a979b11e45d04bc188d60aba5c3c2a108ce2e1a598cb3105192c8e5e08452959f168445348bb82562c8a2a7c5a107d62b3c45d454b8a96153c2294b4588ba0db42ac8b448a5b01e4174447788ee14b42294b87895a114a5a6c06d00e6196a1b0c3ad06ca0d842968b5096430dac14d440d830e1032419c83f106e0cc4419494d896e2c82231c07b08c511be02b846e8c3f063421144a792862534166895e890b15ac212446f890a0b1a0cbc19709fe0a6423784a68bd717ac5a6439d8a5e0e72302c119049a18145c345f98a1e142c2c445e18a5a1624287839e8a3311a42f84505892a154404c8a9a842f187c0e385e10bf2085a028c51908f2014402b86528a07141428185889797039c07a8b0c95cf12e457341178306045c05a4bc9842a19825e3c34909b2168c27c441d8b3206141a3841c9783006c17447b391d228a416d8a0c8f272f043c9820b0f652f160d88600978712042c44bc1842a08343c3480f8a6a0804272880e977f2e2c0108b0d009608025dec7b5042a1faa101c19904052ed6006801500c52ebe0c188dc8b6b0e442da838a975709dc559c0eb02b1036655980d88a77122c29d4afb830602bc57d828c974f110c0284b1d86662c725d2c04d00c50b9625982e4972f11e424d4b9584ca1d2a592c74d0f6e099c3cc478384ca1e0a516c37d0421285e5168a17059a283a45dc54711751a0e0c6868289a7134c59241a5832e0692194c46106510c5618a8856972329a44ae82f314f5282617b82ed141128565068a1d059628525c6c7510f3a098c3d54b798f821efc19d87b896db29844eac2fd12ad089611284de843f28dc4ea821f133d2dae026885696d326dc4f181bd15092d964ab8a7505e629825aec9950422282a5acc2eb13f9275652689d5037a267a5a6c997145206f44e54b4b88d22e4a5a3c04b168d2cbe0b683bc923b0bc44a7491b923a0bac48d4b2b940e263c0de89c4960b05fc2764aed88fe06ca550c1d915d9129e2538aa10329105e2cc84168c03180459744ed89da19823d1c7a30f6523762768b048cc7061c0c0874c89db198c2764601920a2374300421183a6117c0188b588413082410886ca805f02fc1b9802e8553074c59582a8968f11fc0da4a2b941a28ac1be8968968b13f428f4b4191d2272c59fc1bb132d2cf650a8a0d059e23a256dcadb14392ce650a88e905aa28a2597c8e9165b28a40e189ca8f471e8c131875a963f23a44cb81c9145127961318b1e930b1ec43ac82630f4123664c288d890a712442478852930b27940e181c9130927964dc81bb13c92b6e47482d91419144e2898ada964f285450682cd14512c7e08c82e08cc3166c148421f88be087a276c59b09d916ce2cc8660882f16cc20b465f81aa0e3a303c1d9024a09cc12e422584f207641128afe8a2b089c11c40cb81961452214c65f0c0e09321cbc18d0af2160c214435b86b60e5a03ec16d02ea01f45544ae1830a021c1ee8ae096170b7c4a74b098336) (ReplayFast.packedGroup 6 0xf143858709065602541f885470d360f04043811902ca05b438d85950b7e19d402c80d70225020610b83c3030a104c1e2870b0e120cac0ae80950d1e0a4c1d082df07720c0417f8081010a12f438f83fb0b1e2df42a083690c7e190431b862b0c6a193c08e866f06160e942ad8473099a13f422d85d50c36101c15d82aa8773188c313862b0c8a15bc1854217878a1c2c384815d003a003c150854f042e023c2a28711078e0b7c53d4217878a1c2c19584e703d60a7415084f50a720ee438883c705be254c53f821713650ee615082a3117615141dd83b90dea1a6c0b7854715b21c7c0e784288a9f1c24195801d001e0a845ad87110a8a1a6c04788d2861b07640f4415d8e320f1438584c906661c242a78715069e1664186844b078a1c2c15183f110ee1c4437a83c702b90c362cc81850e1213241998095003a0a74007869b011e0f7404385bf061a2504167c2cf0e09153e385871906660d342258709003a003c1508b110a9e1a6c0478711010e2c2a33bc3ed0a8919361338b88878b13941e245f38dea150445d8710878b0a7c15080a10641045621381150be612f41e2444f853e0a8426c8320878b0f14227843d053a0a8c29383d5951629a41b88a92879b040c1cc43c58a8a0f143a083cd0e510f162a283d5078a1c92304c4d9063117ce21381150d5617cc1ea86a08be70a7453482a70d41109e08a829f0cce109c5c186a8884f1a742d1801d053a003c14f82a1031a109c1a486a1011e1a9415382b9127a295417a8a508af705942124545824e0eea08ac6a7156605540938739024a1bf40b781150af61cec386859d030e15142f9872d066218dc39145f3853e0a8419084e509b21b5c39e86890e4515ee0aa807f024a1bf40b7829f0e1a15ec19185f317061cdc07e86ec8af715ec14f82a116222cdc18d873f0e7a1cb41328b1c8be704540c181250dfa0a040b7857b024e1ce4202807f0b620854333873c8af70a7c1508093012a15ea0a4c0a1029105560c480eb02a915ee39681490dad0ebe09080e702a90d9619d8416858f18243e640a39546028a15bc20f1049028e1b285f3014615ec3268b67113e0134163853b02d205d432581d9056e018c01b8035006602640b7859f0b46192c0ec81cf16ce13dc0f182e702a217ac33b8b650f3a1f4c3a887cd171a0eba33bc83f10d90ade2408289056e162425e834b15be10941d5839a8c9b14d45b385a88c9311845cb436581460d94271caa316cd0d9605185f3009a16a4163846f10ae120429d81fd02de05a41448049006a00dc00581d9088210dc081839b06ca2dc432484e3085e2b7a324c42d09810d9622181d9044e10dc1b2864904f2159411c46498a4e182e0f1823886cb110c1b28441086e138c2a38527057a08e2283c5070f9d162e33d8b788a772d9c42b82008a53159c2b1858884ab119c21940a381462ea412a85ea8a13083c10387f48147028c187c79504161ed2051c0590cee028c187865688371ea41058788861f198c2ca8793097a14a42ac833d07b60afc322810708360cf42ca830e8837106c284430f8f0e1d340498087115d0ade27c825588f22c1a051c6770f2615ec0268063006e00d4019800b001217cc15b818d0b46193423c848109f212f41a485290b52028c2c5842515ca0f0c12a8aaf050e228c038829704c219242ac853b1712021c179867f0e92182c187425582e20eb42c4812d04aa2f4a33bc04d00c600d40198009031209bc3bc46678b462b7232bc79104161ec2326cb55113519263cc820b0f0918be0a88125035d18263a888a10fa50df65308a8706fa25d22f1c265171117161f082a714c50a961ef8181157109ae1d585548383070415282f30b8a06e413545c59256071c48a458187b60f543ee457b89b22daa254c4a90956162210cc21916da0bec4a145598f56082c3c5453b8f1a082c3d645298f2e082c3db451f8d6e082c357450991421d22060c4370181141e2738215045d077626d81dc89f71ed43d282650fdd137e1078830896707645e9443389be114c2578a9a886309dc0ac442f8ac2158c1c8442d8aca159c1c843af8b1e0f7c33b43858ede0e143b48269102d0e161318782829f053c42d42e796ce0b9c1c2422f845e1eaa1c4c57915350e162a881fc86eb2ef4109820f105d0dbe103820f0fed0d5e20083fd05cb0ea41c741c185ca26040e089a885cb071c0dc89dc854b0a940e381b913c10a964da81c1130509f622d8b0e834711240d1426b83822482110c213040e0882117c213104d088610787fa83bb167c27c41d783ba075a10cc2f713a9077617582f312ad075e53a82f912a1069e22f865683470774343416b89660ebc174413f875e0b9209bc5290a7504d60be80871129037608c8267027d02e61e986808113084c10a87b68083022444b8041045621e2020c87d0112225c5cf88b7008222fc1b781a3113a04d405f802d01ba171c3338b4506ad01060448897008208a444e40418172010431988a2817302e44618089112e2e7c45b8041114621c41c48879004e13ec2e285e30c9221f205cc089112e010445182870a12089c0058b34811321f40d1889d043201044518089111204dc0b58879047200b454c887100ce02e4216842e82d701041c488a2826f04dc45f816b034622740448889048a0a1c0b8828910f2055409a874b0ec1)) (q (ReplayFast.packedGroup 6 0x436883db01f712f437140db84ee03ec36480010d96060c06d86db0b3a1b4419e82bf0c82193c25e85e30dc5036e00786d10d96114421f844d088e003433383f507ee0fb436a82b50dc61b6459182650d9e0ce41538a3514660d2416f86d28003000414086928003000413886c904421b2c36e859b033a05fc08c826304f208e406b828d0c2a174406d40018dc61b2c140869304d205fc110819d0ce618542e880010472035c09c86c902561b641e9811482731b2c134817f0232036e09c807f1611000637186cb05021a4c0bf86730c26194430686030c2a174430885c904d21b742cd868b031e066413686c90232092c12686af09321b1c3708209091a086c10e852b0a6e147428d82930002131c0d688830bb100062ea85d70b8e17d40ea800100ce036c09c4293894613aa140c221033a09dc075823881f706740cd827301f5088636e85170d96166c37086c70d5e14ac104848d0a6e19c430b81830cc104ae095822084e306740cd827115fd0896007822480e701cc55e425f89e213dc28141bd837a223a06cc46d005a0362117c22f1412286c1758a0e845f286450f82f11415017e359805f0ded08860ce819b0aa6097a10bc18107ba0cf404385be838b24b4584419384421e4a0c8c22f041e141a0bdc18502e70d1c44a41658bc62a94581415d892217f20abc5a10d0504f626483a6826b0cfc09a411f810e199208ac17f023604f2083c1730b1103f622f88b081f7049412b40f9947a0b345264069930e0b2c16b8a72800b001431082e2803b064401480690725005e22f82ac801f007400b800f00c502be0eb8b6514b60bbc4a140979722025c52d82f512850256179895e803b025400e409785e20bf44a84095812e025410786ba812f0a7c14e86df10b210f422280fa812b23a414e829f167a005c22286bb032606dc4e54085892606e40e2408192ee29b44be8373151d007604b871f015e1c54040801d001e2bd40474081812e1c7c0578715010a02041fb81068103020407c8337053a0a8407e4085812e1c7c0578715010a1c4404080f9066e0a84151809512620e8c49a40fd8a721c2204ac0af0e2a025404080f9066e24e204ac0970e3e02143888405010203e419b87190d9a024c14283f70e121a6c19f817d023616c404a80fc820f1c24043869a815f02bc0c280810d9a03e438c84cb066e16ca07cc097097a1c7a057c323068e0cc438c81570e15025e083871901f2025c1918157064d025e07c87150e120f6c08387190b1e025c34d80af01021b3408f85450e22057431f86410c56193c442855d0e160984227870502de05a42f3811482af0a7c1508608823f155c07c811f07420fec38480970d36057407b815682bb03e44c4871482af03e438a83db0b1e02bc14e82a30c82193c553855a823f03e438a870907b6163c04b869b015e1c441f7870d023e0afc320864f0ab6147438d411f81f21c541ed858f015e05ec38284150c82189432788fb0aba01fc04b869b024e09840758150820f03e438a811f0786041a08fc0f90e2a025c34d85450e220f24083c0810d9a132c2738337030a0d1c20b40f9812e1a6c33b87110e1203e41fa870d020e055c38582df023d041e2ab844a81f3025c34d85570cce112a04ac0f9012902be15082a30a8617ca04bc2a3054205942ab844b02ae1c2c0ae88bb0dea020436680970e120f9c0be8087065603742e585cf0c56041c31384d3015e0b3c18141658aae112c38480810d9a1c540b2844f01222d5c10386b882cb1c540c0858f0e120f9c04086cd05420a8c3858327057e18fc320862b0c9e221438888bb0c9a1bd20aec7110e120f9c04086cd060a0b7c32a86390c5a0c944424157853e0a8426c83490631047e384829d0542047c382408587d6021208fc2a714b504760838645057d025614f82a30731021615082a30989020604084db02b902061e2870b05420a8c38480850dea22ec38882df01020474043869b04e60c32040c3c50e1605740408715010a1bd404a870905460a8445d871105be007414e800f053e023c58d83f50c0e05d4386857d073e1c3c1aa8a59054e1c1208ec2a112a1025638482a3054222ec38882df0656025408e894f023e1c1208ec01d001e199c047409580fe021c34d818b02ad0216040871502ba021404a871f023a1a6c2d1827b0566109a08fc29d053e0a844a4893f09ea0b344aa411d8e0a168c384801d053a003c0978087011e231c341870c812b02140408715078a1c2c384815d003a003c15085430cce1a6c047817d010e0f9c13380dd12a6172c16f86030cb20eec388408581021c541e2870b0e120a7414f82a10546025438f808502fa1a6c33b83f50e221c3438282df054e294415c83cd0e1d0256384801d053a003c15083f707d60fcc34d808f0e221c34382808705be0a9c49f408587860a041e2870b012a102414f82a10546150c042869b0232099c06e85cb0c0618d42d3887f01f21c4432c83c10afa0e7c07ec70f01fa1ba2042c3c305020f14385832b012a102414f82a30cee1c4416f887f023e18e431d85af0c5a03e4184870507320ae43874081878a1c2c384832b05420a8c0c282170786020438888bb0dea021438f858f0a860afc32085cd0c9e1c6c06e869b07de1c3428e855a81bb021c06e408585460a84040871111761bd410b83c3030a) (ReplayFast.packedGroup 6 0x117426884cf030100361418001040e024c142803b04c209dc149800d0d5a1a642a180b90c2218542f685c1002a02b405a8b3305f61a7a00ac001040e00ec0ce819901c2122434a81ab00be08cc0e689c3139e259410d80d8801b00ec13b892d034a0a3401d827705260a0c00082070126007c00a801b0332003455f808701ba2b2414e41a5807609dc14982830002081c13081a50a862ccc1e183e707be0a0c0d68285089a213c393823109e610820d2c283053e0004103828503321cac04389230356069214fc03b04ee24b214ec917162e248a149c18302fa1a62146c03b04f21c72141c03b04ee09e413686910d8a0a0c35b86b310ea18542e880dd0d790a2e19e83db15d503760be83e701b9047e1ee811e850b09e401d4283800207ac103851e838b0714089405580aa2142140c0871595054e091815284f7027c010420387de080a12ac9e311b60b644ed424d87d210940b38b7084970f6c1b2424984f60562123c47d1785003e0078432847f003c12a41a3801e068a11ec00f15cd08ee007854a8443003c23b421d801e2efa091c00f024508360078bca8413003c4a6407d801e01f2102c00f09b907c6007889881d3003c07440e5801e03920f7c00f09a9075600786868287003c0a141c5801e2aa2082c00f0209008600780208377003c22941ad833217aa0d2c03b04f21bc20c0c0bd09fe06920bdc57f09f1041e0b8810682cb16440b240fb830203ea078c43b01e10576295815c82e709d45a1416384d20b8209bc593026d04f60c3841c8273212c419412b83062f22090c00f03d6000458640fb8b1e1062078c443096103864828b2c81b70484070405f846a00ee06d803b0002082c10687168077066c0f481c50076017c0c2818301f5017e0cc80f1138a066c4f4805f111601fc0e2803b025604e42cc859b01f504e60e2803b0e2e167457a8744825700040f7812b03e2091c14282090dde071401d800102e6170c191833f16221c9a095c19d033600ec57f86f901e2000425e87010996083419f8baf0de503c601d84bd01e1045e2cc817a81f72bd438940f1800207ac0c98499007606740cd8aff033217ac4f689fb048a1aca06dc4bd007502e62c8828a8167168c453405f800206740cc819b13de27dc0f689d08077000407880b300be1adc379803b040e02e40d586e6817306740cc819b138209144e1403b8d6e00041038b090d6e11340cc8b2b0e0e08c401d8b591405017e06d80f10002081407d884f00be04f438180b906721c8205cc001040a066411d84f5176a180202fc001040a099402f80b90df103ee00a8199001a27144c781bb00c6238206dc0f100020a140f5819d0332066c36286b3043a164428f89c5111627a44fb8093030603ec0f882470c2a18340b185d9047e1ac205cc3390ded017e000859104ca024c02f8116816703c409c80b301721a6435b8001040e066406d40b98332075405c8873043a036e584884f176a180427a885d01b604ac4c981bb11c902e60ea8b0914022ee4558892d109e0fb43b140b381e202e40d681d501661d1c13286fe816706b405983c310e604f41e383db0e86049c0aa413d8e56099437c40b3835a066c0f4859d030e000403f80b304ca04f45af40b380021cac04980b2843b1b1413286b2835b066c35b871d0e26163c11081e90002081c0d640b9800202e435b871d0e260884103821c84430f6c383421d8e3a163c0cd81e9035b000403f870701260614059c33d01660afa05cc0b90e8e2c2403f859d00021cac19e888c8173075400081990b220a2c30a860f0b82193c0d680b9161201fc0498183015a27140dd898e8407049c0c485e6817302e435f41d5800207ac102851e835b1644078855d0002150c35986ff040a2bac09ec33d0df104e609781c482572ac44e340f1833a066c12b8125125a07a206dc00f08a210fc2268447164501ae5eb806a81730f6c35e400181e2000406d80b904060d3a078c001044203c40d68331025503c607881d50d6d03c611081850806075400080db0332066c0788139047a04f45c581fb0986024410e86ea847b00040ea80f10272085411dc19d033627e412289ea8273080c36040f180020884078819d0332066c5c5864b03f615fc55a87008257036c0cc819b0c961cca078c18501b6067410a80f115d604f437d812b0e5e0f2c1e486a30a661cd2078c0db04c204e437d8b0900fe03c2110c0b903aa1afa10ec283033a06640cd82150b36060c4fc89eb1392091c104c249047608f42ed42038332066c32541d5800206640cd864b0002036c10181d5035a0cc439941d583320752101c0b903321d140d681d589322da20d6c0b90002036c1a383330e61063e1b3838c827306740cd825704b205bc2bf8202822b060c09e40fb84ca0a2a06dc0a109ca080a05cc19b033200040fd8b8b02d215e4325842501720fcc42740b9800206640cd864b171615e40fd8169084a02e41f5884e817300040cc819b0c962e2c2bc81fb02d202e4212892d07fe066c2b581e8817315e456e83f7109d0006365819b01b61a4c0bf80fb00021b8c2c8826903d202e403f86d90da204ac32186c88173066c0f4807f017103ee36880fb0d96036c349817f010e0004371859104da15c43644001897a000207dc0db0d2600041f380fa81b7000408a86db01b60f0c333411581b6)))) (q (q (ReplayFast.packedGroup 6 0x4404f8ad50cb512d647c80a5128503ee3e687d30ea203ec3ce44b180ea05e2214c411117101be037808e883710a420d441d8c3212c21c9c7bd0e9e1ea43e2841b02c508861c981bb044210721afc28706bd050e0738142826b166c09a44b187d22b7a08ac7a90f7604543e044a981c21d3a08ec11d16310b763dc833d0f7d0b5e4f382dd12160b5c47c42dd85ba0b64535437b854e0dea251c251042d0ed6008812d03390e365ce838c868f0d1c3f34383876a0e3205ec0bd017e28c2176c83d103209a43b8421d85da0874416826710190bf63e287a905eb09943cd4003800625c2176c21d04d2098c409416d85da0e0c0b682f485d70be4175421f9486087a0b6c2fd1239059e0b68166883312b41d840cd819a1062127c1af049e07a2225c44b10a61f3c24587d089370ff42da449382d6124a24cc98f034e27f2172c2e50721124e1d9838a85eb250417a8a5686671f1c19987ce83c329940f08a788923282c4ca8a23145a259a247cb8103d11236064865e8913255c53a82f51505121e15e81e888ef0fd44154473964e0842238c29f09810786179895a83a712d40f0825b08c500a60e98029033d11b627184a0881f2574098897887b3103c49382f313bd0f5e2c98134852b093c14a822685970b2c4db43a5874a2872016c3d907ae1dda014c029005a243a22dc46304b62ec21b5c36b151d114e3d787dd04d21d4a228c2691015113e11a8446843b1d9c3bf82650ed900d601a821c81c303843c084910eb511364cc82a91425000e098800288971ee441d848d107111264c782a913f9110621b84410579111e56084af03d110ee224843b0579025653e809514d510162be81ee81ab0e3c11c80d5001a0d9a0b3c16702a1003e000800e847f000411f42ed86460bb2138c577080908961388224834710e40d1443f87ce10fa078c44901e1075600081d484a7144412941f5835207d214cc4830359001614c8004803b0a6400e44458b2613a21b0c4ad167d034e0698360887f099c30241c3838611c2207c9d913ae0bbc49241ef8976000410481ef090d0fbe1f7840f0ef910f628485588867265c1548a0c86f729a4536837b12e10dbe1b78432886b002c02444338f5e082c3c7429b85362762214c207041e1fca05ac0090169109e1078818884324bc48543bf87820efc1bf84008813280c4ce81c7148d075e0eb81c714d50e0e1768a7712b20bcc53142ed85da0e0a1cfc39f08110b3e1e0837f059d1076143839a883303440bc43df87be1efc20687a8882f1f3432387aa882b1d3c3e282690f510a360818b510b0a0a32208c411164a09a413187a688231d7c5ca874c881f0f8c1f3885488170f9c0bf84098b222cc210cc21912ba2a0c17c8a68874f0e9c5d8440784c620421f7c41316ee10ac1eb83d90ef50e0e1f78a5d07050b6e4818a6305b62a2210bc217035903ee13380fa880b15f40e64085810a2d02201c99f053628da1fbca0d0536265a0e5c1cb038e23521b9c219144d04960938124842328ac4cb821114190a46134864682e305fc148412582e2041c092837287e306a40d981f5808a07d21f7ca6314ba25121efc7c50f7e0f7c3a742d187b60b421f6c23906c60202129c25301a2089a1e2c9af078a2462175c2eb12a90bee11c826f044d0bde1ef877285db0bec17682f7127d0f4e081846902b6044a1e6c59713c90e76142852685a30f9c3ac4069930e01a452982d114d506ae3dc81ab0ffd0a36146839d03750f262978486878b26bc48d43bb89b62d1a163c2c70f550ee646f82d913e506ae0d58808875b06cc2db81b0875703cc15843a78a9a2bca1d2ca2905ae28321d1c1d714190e7e3d085430fd10e661428287071d0e4e23c839c8597269c16589ac87070bac4a94373853e15521b2c28715e105ee2ba817a86bb06740d842ff80220bfa072c0e502250bfe00382fe842f103c29781ba82bf057c10b4355959a232a19bc23b06b90cae0ab835281ef03dc15842cd937e269c16689ac864f12bc0dd4325834e250a16ac18902a10b4e16988f5064a23c2169c2d5147e0b4c52342d585aa0c9616882dd11dd0b5616a8a3a8617257c55d8942861300ec106c16f02d208340a84307890606da181c29f03750bfe009821c85c705340a3817885c30a141188238806300c422f81c7059a10d2091c111021605e2013c12302f1000e2f280270b8e16e400142df825a05e2167c23b077d0aee2a3812c85730e0c5e042b58ae6144a156c0e301de0482155c3e916e215dc21242a38b422ca2150c39507560eb40d6805506290676029804f02f101560ce8054848f0674123425f833a097a14fc19d09510a760ce85288527067446e428d833a1782037c19d00dd0a1e0ce85f8850b06742814049833a0122141c19d10d108c60ce850c843706745b941f5833a2bda0e6c19d0d09050e0ce8142818b067406241ad833a16220bcc19d02f1033e0ce85f9019d06962ef85ab060d06762ff840b082204e445a418188f6126a070c48b091e1d7200fc01f0eed03661a388bc81731f4c1e487ca816b004403140ad850e102c2d08549048d017e1ed827e803f1d943b5401b87b6103200ac20b041e1e42006c227045215ca000c2830002081c142803b033a0664006826d04ee1c0c34686f30d2e21d43068ad30dca06ac02f8233138625fc0fa89cf12ca) (q (ReplayFast.packedGroup 6 0xcc212856b052e008a0c0c04d16d611f41cb82c8804715ac01d802281eb03d41a98115143903d6051802081cf013418a80238ac6159c10b824717410086011802103ce19aa011c0f500460b5c01180e70042078c0f840218042008c274802101eb008c230864903022dbc0c98b3c8043008401180e783261eca064cad70355008601082d70045015e407809d01420b12010c19d03a6062c010800f851200040608161069a2b5c5b380a103ca07642f4800f047e032428080570a6a08e407a80e683e32b5c1a641d380460674010834d15ae07643d9836d11710086000834d16de2b5c1fc81e5004106ae1a8846f086e22aa0cec02306a60b5a0a2c1930f1e1f643e487530f5e132c19f8b0481eb076c10680f481c7038c100411f80820a7a082c90d06e2241a07ac0f5020a0512011c49f004504561a0833f108d03c61a88ba881cb15440f440c981422d8408b40c78e92021c3c540c5943e2564052890280c31f4408f87948047008c11a80610076008c06284470182031c0c6823701ca022c04681c4818b01840628022818f008c03080c5088e079406340c58ad22c02011c02300c203c40f38277018a0322078c061004606ac06081e303ce09840c6828915ae0d3409481150c0203c40e981b706e60e8c20c819c836b021c3ae41ab831a168424240e5900606cc300814f0f521f043a787c30f8a10542af849880a7063407240238046014c30081930f721ea43e0878903060cfc269414f8356112c4e640ef83260ccc3e784cb0f15014e011806101de06a4022818d0362014c56385a101d6094c11c40ef80460184062c1a9008a06340d98aed0182120c2d0829d17560aea011c023018a07940fd80e3855a2c52062c02316ce00ec030818d03d218040ec81db0aa207c414482ad01d606d40c68109018a2bd415182de80470a24030802303ca2b5c0a7402380c22a8c094818d01c605840f4802303b2007c075827a81c70184010c1350b420a2401d818d03d207e40fb81db09ba08e407580ef01c60a8c1da8020829f0d340a788a7162a0e220a7c18d021200e40a7806e83e300fc0e241d3846608a422682a9131a09f44b041c98456096a0dac411043d014e0608161036a004c0278053158e062c0a1821b0a29031e0f48ad700c208b45dc834d0252031c12c885b045e01b2063c22d04822b041fa80c7034f007c5024159883e11c2073c1e503f2039a09ec1a7133d04d611281728253084c1c2411795ae118c0a440c98c02135203dc569100628ac09a406180c207940f181cf0192045c03d8600822f1ea43e081f30f1101ee09e81a9100612bc1a98ac102520dcc1d1807b03a621ac115896b071e045a09ec1a9100612bc0f281e3097e0d4c09483730746158c2b383b103ea0e9a094c837107220641a087ff0b3a17da064c353019211b419640c981922872073c0e702b103c64c88a110392238a073c0e701ea07c2065c1610182119c5c38aef064101b600f844880c3032c0f3835300da01840788241056a045e41a8841067a2074421821516b903c6065806d00c20584060835300fe03c40d4804503ce00ec1b4811710062ea45ae832d036a014c0278ac705c60bec18d411786d20d4c56b832d16ba0326462838480c3030403f80f103ce08ac0a18abd0252007c030406d819601fc078806d019103c63008b790f521f043df8183022e08542768789098607f2064c0cb03ce00ec1fc823901920ad409e40c9885e10b4078814a80db12fc065807f007208dc036860101921f043df81170f1101b606581a9028601145638abd00da07fa243c08b011a0082204ca0d034e265a074c08b011a03a21fcc5610aca148c0a54143835201140a143858f5208543e040e9831203a40e2434f83520114046808b0312050c0e24061958e0d3c0da4023931e2384011898f140e238403089fe869f07ac56b834f065a2ee4204899d13e223c45238a410046116445242138426083c410436d870a084c208435195ae11bc0ea8ba703f509261fc8248824305bc0b48150819707a4130836d04ee032c30084868197032c56b8350819703040d940c983fa07540fd85830afe048406480ca86a304541a8832d09d723144ca8a210392239a243cb7907bd11460908a9a86db12e425f8486803f007c1b684510486099c00f44e98c922162271cba903622bb4027832085f72e1c1c8427b81b60bea04dc09b04f50816102823c868319ec1a0883881e308ac07844dd819a0a4a03ec07d022508f616083c8829707d411e4145829605140bc44d587ae1ee2135c5630a1e09aa1ebc7c10e9e1f0c1eb8788826b1dcc40e8843106a04d440043338666135215ac239056a020226ac7510f562c143e742ef94be0bbc4a344078622025a09ec841103a04f442143d5958a117422c8a6e84b3096412b85750af50dde1bb83e507c61f4a1bbc75f07c21d421b5c36b07a90db6203882286d70dac1bb836c86d70dac536439b82060e6c268c57709a1134e26584ec8857218c12943ef87de10aa268c57d0b06085a129c1b306ba094c0fa43cd810e0f32267c57d0b06161410b44cd895a14b2264c91f134e0bcc4d8436d86da299a15ac2b517390aee0d981f50a9206a402281b303620d740fa801100260aea263c0870e990f7e20a83de898b0ce41a187cc879b1d4c3ed879f079a1eba161c2c30592) (ReplayFast.packedGroup 6 0x2b8c0c6805509ba101412e4071847207a40838071019904c622987c90f5e1d4c20587dc820f0b840bb81e904720b841288226807b00f4551813b15c62c541918001004612f427b84f1096e12ec146813102b2000425d8aa3096e0a3425e8ae3162a078c13b826d15b207fc0f881b306ba004c221818d15e202041b783ef020d056616a823903d2068c08a81f504a206045ce821d02b104c627884f70a320eb40058b1b15b20a4c305407d8f661804204403d82762c541918023097a194c01e82610452078c13b826d0c02074c01f813100fa1b7c1ef407d89ee00041a4818d00fa10942d683c305ca0ea4040818a826313c427b8323035a01541a58401080e105a02acae3031a015409841d38c022c5432985191626001c1b481d303e6033a0e9c3690c022c5432983230262105c06789290cae1e1c00d8796819f272c0678a2880f70b0403d4131869206345bf82c4807b008c09d8b150ca613c427b84bd15c6000416a81e905c21804104803d018e074a01ec4f109ee0b8411c8ae305aa146401e8251048e04c40f9c41b087a063c1aa41d39172106c50241ad871e06040e981ac83e30e640bb8181872204a41c74131940a24dc4b48b3902621d3a09dc181027505f6300842907bd04ee11981e902f207c401184bd069212ec0ad81f2810f05f4043813a83e7154411981f301d6031e208841503b20c2c3d980c7087a082c26341f39172290c3dc41f18646008c25e84bb033a056c11582331756025e1ef88b90f6610440ec845b012e10f2062c0f9018a0d72099c13316f6103a099c96f127604cc52541e188d2003a0e8c1d1156e25b2083ca2b0f66041a0e9c3950902142c2984107903a09fc42040f581ea1d7203cc32100f2041c1db82e88397237c0ca88fe837b0e940518068818b0fc41db80c4835716a444d852f15c905e658f81cb084101de0bc80cd00ed06a65468a9512f619a44df40cf932e27ec0de8968817f25e454589bd152202fc5cc4019819e00641b34197933626844d589a3032e262a0d1c2e10a620c0a0cec0f301d610020cdc4670739053e0a781e082bf057c5704193840e1ff20c7c4c70416031a0c5c7530f920dbc1e640a985a202a43af40e5955a03920c0c10d00720424075806e82ef07d41044173896a2832062c1b315da2b7c14c40a987ba1fa2053c0c50152029a0acca4f1492267c334896e808b0114522414f85d60bba0a5c387176d04f609e8a36829314842b08565029501ee03d835a80ef01dc14a4071809e01c209ac4e1047904a6255826a822f066c193411586d20fb207fcb4b07a503d63f183cb0fcd02a605580a9119903be19284c881cf13342588ad481b32894317407b8aee133a022c04512e900f6005803d0a29011654080bf136e255c03d8a84807711a40ad82488047003c5a5803b03c6008c007846904f20af421d8277088229c4255809b092e06fc0008469162a2b8c54d82cf032606cc30080450cb62874077833907ad01160bb846906a606345bf81130a6203fc0ac818e8077003c5a580f5008a008c007846901b2125c23a8465159e2c54071831f032600ea06cc0f5008a008c00784690c02026c31985f103d2001c00584af0982055c124858b01b224cc5108967140604c425440d98c02162c0c98375025204d407382d3130a1e8c331848b088a036207ac00f08d218cc07a848e808b026c0d48045004608e408a804b15f22e3c183847f018205cc14e838c822b06a40228001022a079458a834f158e07fa08ac00f08d207a41d685f103b2001c0058bad036d03e6551814909c503d619582ae819719ec08a40898112137c3f640a791d6029c49c409b9626003a038c1f7036101b6237831d175100ee1968a1c80470eac007c49f001d008607c8a36801f008405a800f046a00ec2338111021e03d401180c115822e6c57c84af034607a40c9807f0066023c593807100c6053c0248013028e026c117400f804203d4011800f03c6043c0608af901962d9c0fe834d0af201a44538129022d003e010810f01ea003c03481290421003e03680210046044408780f5001e032a036c0210046030457c80b501ea2b0c0c08b6705ce0d3403481e9025207641d1806c8303008408780f50197064c239409b800200cc1a6809b019505161ea8ac5135611544d4412183fa08040f28120825b026c18f4117822a124207ac0f50042008c11a8ba50066111a07ac0f500420444087804d004602d40518ba51546002c01980e7145605840a2811706c204b208bca2b022d051613b827a825b0e8c1fb40e78a762d9c5d380e681eb00845d2803300162a8c05180b50222042c0878353009a008c060834d16de0b2418b844f145603d4136827700822abc09682ab022f17ac0a240f584720a5c1278aae81cf03240ec81e30a29008e01184b9097e0084088811701ea161c2bc8001114e10941a680e709ca064c59340f586a619ec07a8068822f0084088810f0002008c25c84bf031601a45938353069a16840ab82a3084a045c14680410ad20604402418b8042044400084b9097e062c2d088a7084a0104073418b8042008c1a9867b01eb028c50e407b88b21292011c0f5004616844538af50b4200841a6810f0222055c1518425022e01ea0c0c35f010103d61a9811502522872011c0f50b42008402684b9097e060403180b50222))) (q (q (ReplayFast.packedGroup 6 0x13d4277826103c6079c014831f063201d40b58373086500a629e81391266265450589eb08be019c014883d106e0a940154029874604fc1b9401789ea02ca009c013001613bc230841b09ae038a009c4ef0016043c27a80b3097a106c17f84a10272005c32581cf03c60764090801f00aa274c0dc899c8017010425b801d09ea13cc27784610052002c009810f10b1004e23084ef09e613d4020801d096e004c014c00115b628540148bcc8017007400580138146004a005c041096e12f400e84f509e613bc230800110b2002c05a80b3051a00cc1b2803f158610045ea839d008e08641f78051150500fe02084bd003a13cc277846109ae2f541ce808106de075401ec1e3024100ce27984ef003a13d442c8041004a15f425e8399007a049413b818900660b5201ec01d09ea216400084b709e601042778399097a0094230828d001606ec23d8369016602d4561849b0aa6124c1658609027200f40dc83d9053500f605780fa804b13cc23082830939007627a88650c6619aa00bc47b036d004e02084f510b211e427984ef08c2000400984af022e0a1c1428231002e00f402b806d09a20cdc32e4017915221640f28ba9010a0954012801d05b2232c08282f9002d00760ef8a67145e23e45368943033e030c021845d0bba00742fd8a5b0c3a090c5d8401389ea22a401f8adb10b201e40428255004a0ee40f68adb0cd60ce405588f901fa17742f78013039500fe02084f515b6216427984ef1152019403c808504aa009419c80ab11f2233c00b88ad06d20de4486803f1211019627a8859008211e427984ef08c2019203cc46101e1019608b82850462182a012c00105ae13cc27788a915b6118442c847914c203f42ee85ef0c620094335804103ca27d40f6819514ea2ac425683a103760a1c142823115022a1c1be81d0804b03f42ee85ef1202010c0128041000219ac01c81e513ea07b40ca80df14ea01940d08ab1011e0824093823b050e0ef203bc1e5019101ce025863c80e311640d2888680772c4c319803a80a30d0c426403380660122023c36915e20daa01fc569033500f65b38050806b108c21285a3069900be5a5800e805700ac2dd8b488053040c110401383ca2ee456b81e7156215cc46f88e911e608ac47682450fe207b446d814300e500461f48359049a10942be88d0801b08cc0e440038082000c27a800f06522b44292802280070034001801106a60d2c27884b7006604440858063174a01240378047153d0046006801108ce08dc11682351696000c000800f00320d2c27b84f1096e097c1ce8209002602845b38271154601e40914013822202d45c780d9035e04d412d849b0017002c0098062802300345a58011003312f40074011801a2d2c00784f109ee004413b8189021e02d406d826f003100460068b4b001e12dc27b80030696044408780290452078c1368ad7018a004451580ce802302d4051841b087a004459f835706f60dba014c00d0216043c0888b4b001e000c27884f706962d2c00081e900e208e45b38077062e0c4c2398011883610f40e0818f094d000e0068b4b001e13dc0018033031a042c2128049028e01ba001c00d1696003c1a484bb096e13dc25e8001002208d4116823704be149c01f80e504120da40c68425070206ac01485eb000500a60c68425039a2e3c186841c800700bc20182ed059a129c0148017000500be52184c9012a00bc22c80bd094a129c077402f922625cc179897080330a4c0d78035047100460068b4b001e0d2425d84b709e213dc25e8001016a06340878495084a0f0c008822903c609dc136801907fe00bc325803d04120a1c040807c805f05140e68aa3171e14f409481eb010204c423981a9038e258c16689bb005e065a01ec3c30002192c01e85a900fa0204069843506c901f62f5818a8033109425d84b700020e3c1cc83e903e2060432582170031004627b818d084a0d2425d84b709e212f45a5807104720b840f4820904f600441ff803d0b520d8c0f788bb0afa0a4c06883c0807b0e6c15083c880230e3c24683e9173a128c1b3400d801a0c8c008803d0696079456b8b85001e12f411b822d046a2b8c12b807d02aa2b1c0d8817c80fb000403e808d011605340e2407d958e2f141fe83df04b610a201ec00d00222e14007825f09ee12f40f28467170a01fc11b822d046a149c1598ac7162a2b8c0c681ff15b2095c212860107d210a41c94011801a119c0088353097a097c01e807d046e10c411a835303d2000410484f7097a0d2c233822d0646149c1c580970c0203e40fa83b308c501f603e823501da149a03ec23503d2073c11683fd04b60d2c0bc80fb00aa05cc18587b30dbe0bcc052831111fd00f6006823500220d4c11b8bd117820ae41b48431097a05e405f8133058e0b443af4011801a119c01e800f097a097c008803f846a11dc2934011846a07a411b803f000206340e285270022076c1b481b10c02031c45c813c80ab1ee43cd874f087e1f1201ec467046a2f445e08525091e13dc57e400d807a04ec319800f09ee079c27882e10472079402a800d00fa0d2a006c0f915ae2ac40d88013001901f658a818d15b210aa02ac03d0c66003c27881e503fa04ec27b81e705c2000425b84bb037601541a58205022a01f406a836e80ab003c27b84f105c208e427884f7162a) (ReplayFast.packedGroup 6 0x1ad43a684c715c2057c0418141060202ec02e805b0009006e00b80110036000c053401b802218cc00182da802f106c3e287a90f7e028458d82f5003500260058003016604e400b84690be2002424a84bd162618cc0068ae3002605ec035802504ee007a012cae301da007e1df83fd0911005e0068013000602cc09c84e705ae106c26d81dd0cda106c28281eb00d613ac00f8025014a005c488401f883601dc275841b03ce2cec17e8a47146a26740188a3a802f00a40a783c5038601c405283d908de252a009c00b0006005c54b85a3002500762d18032802f02cc0194013943a00dc2f5846d0025003600184bd001a02cc0ce40138362013c00f4011802200ec0088013003a01e2009c013002200b400b4013803a004601f80430152004c3af83cf00221d5a009c03f00860f9c1e880130fc900fe02183770ea60f9c3ee4013808602a402080118e9a060c1d08011007e004c3ad82150cc218442e481370e9d010602183e701520e8402087b7007e004c3f6808900ce18442e481370f89010e026804900a60f8c3eb85250085014e0248759009b0f0c580404987ba104c19e84bd0e9e038424f8ae880231d54008875680831f9400887de804f03ac0c48113004e02340b3403d897a026a01cc1bd05ad00de26282dc805b09dc1014013805a0dd401c87b5005a1fac2cd80130fce00f457a875d02fe012414786150fa200dc1e18280806f012400987e7007a2bd43ae80370f8601043ed83e3054e2c4c51c404980261f9c01e8af50eba168401b802d093e1f0c3da86c304c61e942a487d1009215b425c84bf0a4614945e081bb0fb602b41f18a16809300f400987e715ea1d743da82630f4a1f442a487c300720f0c1f983eb0fb61f8c08d81b50092021c06b804d0b7a189446b404d90f602c43ca805915c62a82024c7b5005a1fac2e6860f025500de01680130fce09e401b40418026055c3f3403d805a004c3f38037803a00da01cc02d0fd60d143e1402d80261f9c016801d0eb900b63da812f097a1fbc13487d1036a00f426d802d0082026404e81750122164400987e70d861f0c19c803900a6016457d404196362a6c02687a4805b0f9c09781b50b22058c4f2802c807b12f43f787d1025e06d43da82690b221e5444683390f85004e009875d00921e9408c80410fde099c2c7803c80931f4402a879500821fbc009875d012601245ab405580821fbc009875d03b21ed456b87d506620a42020c013082612f43f5804104ea0d1c1ba87b500aa217c07a827e80ab12f43f5801300c21d72020c7a50f6a004c3ae84bd0fd6098c3e8833b07ba103201ecae10fa1004e3da804100761fbc01e879500260a2c3e8403d8f6a061c020803d0fd600ec3f784cb04961f42020c03d06e9004e361826109f6004c4408223013a121c184403d80761fbc3e8833d08261ed403a805f04c213ec024801303b2136c2598223011a114201cc0390eba1f0c05087d5065e05bc3ed84bd00d60ddc3f781b5118218a431387b50ba619f42c8826901ba15743d2853d154100e63e180a10faa0cbc3ed803b0f6a1fbc589806b07c200743f3834b02ca17143d2886107f500de3f7875d0fd61ed42c687d0805b1e9405b87e2805701a420d4021823e00aa00fcba915da0c7a00cc0190835003611b802301e60ac407582330c3e0434084810f0016008416b802d1496007c006804105d9008601c80648033006426d802e8033043c051806303fa00f401b81cf03b2078c0078019001617ac02a8411004100461f48010809b073c21f4017802e1f2c02687e480f316043f483e10fad01d63f787e70f6a006c3e8406f829615a40b0406d88da06c2026c3db0fc10126187820f032500ee01d8018808712f4011402d805a21243ba83e5108100b601682f71089004600885770aea01b200ac0150f62081c3fc4041808205b2013c189000228940e2401d803a003c05985a309e213d4021401d803a06245b1803701ee0fd45ba82b3006a15e40858027009a027c0248320809b062400e8b6307ea03dc01b80010c7a054a013c001062e0134013401d81d62f3c0808ae3031209dc00e815080830104073406d96e20d64597402780820624013406b832201b421e806b00de000c236406f8696002c336406b80da10f403a820f00da0adc037806a80eb167c3e987ab0aea0b1c303879d04ca105c26287b880df201c0ae842680db10f42d184db0016010a035c7d1041e20a201fc5a3007d0126020803717262d8c05a8049087211ac17483b10705004e0ec825702de004a033c59b02e10196020806e80c70bfc031405183320522023c4bb03c1010e00184f8807f0634555402b83c21302014c0291372115c4d2402988b2117c5324025919223dc17988fc803b00040744017802e1fa41e787cc802f0f1c05c401396a619e2005c04109ea13cc2778461000200942be800b08f2082411d828715ca0b0a005c0130016010425b8025097a007427a84ef0002005c014802b03ca00fc18c8b4d156205ac2a98a05063e05a400f808d075e04b201fc07f02722ab45058a03132a27ac50c82a905e200fc424827f104500fe01f881f103606142c7811c807f0994035402b803a0104012800b0026005c01484bd09ea00ac019c139143900ae02084f509de0c7c18c816902ea01d4073816b0aa62a740d34029897a)) (q (ReplayFast.packedGroup 3 0x2a0a001c0230003000c00080098016127a002c0cb0016032c1918001800212f425b84bb00320034009800900d613645e380170c662c4c1b4801d0836005419a84eb000a098400d837f00890076250807b00ad005e00c80090026005c2f5846d175200aa00bc019001213645e3801300d612f401b8039002d00665a5803900322d2c05a85eb077601cc02584f900da007424a806b03ae0f1200cc0b3169600dc3dc8a1d0836006405184db0942141403980ae800b004418280050fd21ec400a818301422c6c1cf4005802210343db81851572150c3cc800504e6009a002c58f0022061415f86410c4a173455c853f1126) (ReplayFast.packedGroup 2 0x80230006149401e40038002003c0df8047000606340608aef02b617c45a580ff162a001c1648321006a01bc0114003800600040078047162617c40038307004601442d28020800700041a98003000200ba001c003000a000400488d9143a01ac007801117a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15845 : (runProg 6 (evenMask 217) (s15845,get4 s15845 0) p15845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h44 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5466 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1180 u88 88),(R Z7514 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2400 u102 102),Z3579⟩,⟨⟨(R u8 Z251 8),(R (R Z6274 u44 44) u108 108),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7818 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2634 113),Z3879⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z6864 u44 44) u108 108),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R Z1948 u54 54),(R u49 Z2932 49),Z4502⟩,⟨⟨(R u15 Z762 15),(R Z7178 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2168,(R u127 Z3256 127),(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5714 u96 96) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1260 u26 26),(R Z7549 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R Z2501 u108 108),Z3670⟩,⟨⟨(R u79 Z346 79),Z6538,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u113 (R u65 Z1704 65) 113),(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z4156 u102 102)⟩,⟨⟨(R u79 Z645 79),(R Z6914 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2029,Z2997,(R Z4586 u100 100)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z7248 u82 82),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,Z2295,(R u127 Z3293 127),(R Z5254 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5770 u100 100),Z88,Z88⟩,⟨(R Z1366 u28 28),Z7705,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2530 113),Z3759⟩,⟨⟨(R u1 Z420 1),(R (R Z6678 u44 44) u108 108),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1808,(R u118 (R Z2800 u102 102) 118),(R Z4242 u84 84)⟩,⟨⟨Z697,Z6994,Z697,Z697⟩,Z2047,(R u63 Z3127 63),Z4696⟩,⟨⟨Z977,(R Z7293 u88 88),Z977,Z977⟩,Z2347,Z3397,(R (R Z5274 u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5994,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1500,(R (R Z7749 u44 44) u108 108),Z1500,Z1500⟩,(R u118 (R u113 Z2568 113) 118),Z3831⟩,⟨⟨(R u76 Z486 76),(R Z6795 u88 88),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1875,(R u127 Z2849 127),(R Z4362 u124 124)⟩,⟨⟨(R u15 Z735 15),(R (R Z7039 u82 82) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2131,(R u118 Z3208 118),Z5090⟩,⟨⟨Z1075,Z7374,Z1075,Z1075⟩,Z2365,Z3491,(R Z5303 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5608 u91 91) u100 100) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1189,(R Z7523 u88 88),Z1189,Z1189⟩,(R u63 (R u15 Z2421 15) 63),Z3602⟩,⟨⟨(R Z272 u22 22),(R (R Z6330 u44 44) u108 108),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7827,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2647,Z3886⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z6874 u44 44) u108 108),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1999,(R u113 Z2947 113),(R (R Z4520 u96 96) u102 102)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7185 u82 82),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2180,(R u127 Z3263 127),(R (R Z5212 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5723 u96 96) u102 102) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,(R Z2505 u108 108),Z3679⟩,⟨⟨(R u8 Z369 8),Z6570,(R u8 Z369 8),(R u8 Z369 8)⟩,Z1735,(R u118 (R u113 Z2727 113) 118),Z4168⟩,⟨⟨(R u79 Z658 79),(R (R Z6927 u44 44) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2033,(R u63 Z3024 63),(R Z4608 u102 102)⟩,⟨⟨Z917,(R Z7254 u82 82),Z917,Z917⟩,Z2326,Z3318,(R (R (R Z5258 u84 84) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5785 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1465,(R (R Z7718 u44 44) u108 108),Z1465,Z1465⟩,(R u113 Z2534 113),Z3763⟩,⟨⟨(R u65 Z440 65),Z6724,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1815 u100 100),(R u63 Z2814 63),Z4322⟩,⟨⟨Z708,Z7001,Z708,Z708⟩,Z2064,(R u127 Z3154 127),(R Z5058 u84 84)⟩,⟨⟨Z986,(R Z7313 u88 88),Z986,Z986⟩,Z2351,Z3420,(R (R Z5278 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6014,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1516,(R (R Z7759 u44 44) u108 108),Z1516,Z1516⟩,(R u118 (R u113 Z2573 113) 118),Z3854⟩,⟨⟨(R u76 Z496 76),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1922 u102 102),(R Z2880 u54 54),(R (R Z4428 u91 91) u96 96)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2136,(R u118 Z3220 118),Z5135⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z7400 u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,Z2375,Z3498,(R Z5309 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5671 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z7528 u88 88),Z1200,Z1200⟩,(R u127 (R u79 Z2447 79) 127),Z3616⟩,⟨⟨Z300,(R (R (R Z6382 u44 44) u88 88) u108 108),Z300,Z300⟩,⟨(R Z1631 u28 28),(R (R Z7843 u44 44) u108 108),(R Z1631 u28 28),(R Z1631 u28 28)⟩,Z2667,(R Z4122 u84 84)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z6894,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z2004,(R u113 Z2956 113),(R Z4536 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7205 u82 82) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2188 u108 108),(R u63 Z3268 63),(R Z5218 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5751 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1324 90),(R (R Z7618 u44 44) u108 108),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2514 49),Z3697⟩,⟨⟨(R u8 Z376 8),Z6598,(R u8 Z376 8),(R u8 Z376 8)⟩,(R (R Z1760 u100 100) u102 102),(R u113 Z2738 113),(R (R Z4202 u84 84) u91 91)⟩,⟨⟨Z688,(R Z6951 u88 88),Z688,Z688⟩,(R u8 Z2039 8),(R (R Z3068 u91 91) u124 124),Z4634⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z7267 u44 44) u82 82) u108 108),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2330,Z3327,(R (R Z5264 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5811 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1491,Z7733,Z1491,Z1491⟩,(R u113 Z2538 113),Z3774⟩,⟨⟨(R u65 Z449 65),(R Z6748 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1824,(R u63 Z2824 63),(R Z4334 u102 102)⟩,⟨⟨Z718,(R (R Z7011 u44 44) u108 108),Z718,Z718⟩,(R (R Z2081 u72 72) u100 100),(R u127 Z3165 127),(R (R Z5064 u84 84) u102 102)⟩,⟨⟨(R Z1044 u22 22),Z7321,(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2357,Z3456,(R (R (R Z5283 u84 84) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6082 u44 44) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1533 90),(R (R Z7777 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u49 Z2598 49),Z3864⟩,⟨⟨(R u76 Z500 76),Z6832,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1929,(R u118 Z2888 118),(R Z4466 u91 91)⟩,⟨⟨(R u79 Z749 79),(R (R Z7132 u44 44) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2144,(R u63 Z3241 63),(R (R Z5148 u100 100) u102 102)⟩,⟨⟨Z1142,Z7437,Z1142,Z1142⟩,Z2384,Z3519,(R Z5445 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5708 u96 96) u100 100) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z7539 u88 88),Z1235,Z1235⟩,(R Z2477 u44 44),Z3620⟩,⟨⟨(R u79 Z340 79),Z6498,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2695 u84 84) u124 124),(R Z4146 u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z6907 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2024,Z2968,(R Z4544 u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7214 u82 82) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2237 u108 108),(R u63 Z3272 63),(R (R Z5247 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5758 u100 100) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z7693,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u113 Z2526 113),Z3738⟩,⟨⟨Z406,Z6658,Z406,Z406⟩,Z1770,(R u118 (R u86 Z2788 86) 118),(R (R Z4212 u84 84) u96 96)⟩,⟨⟨Z692,(R Z6955 u88 88),Z692,Z692⟩,(R u8 Z2043 8),(R (R Z3094 u28 28) u44 44),Z4656⟩,⟨⟨Z971,(R Z7275 u82 82),Z971,Z971⟩,Z2342,Z3378,(R (R (R Z5268 u84 84) u100 100) u102 102)⟩⟩,⟨⟨⟨Z141,Z5958,Z141,Z141⟩,⟨Z1495,Z7742,Z1495,Z1495⟩,(R u49 Z2545 49),Z3823⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z6772,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,Z1831,(R u127 Z2840 127),Z4350⟩,⟨⟨Z722,Z7018,Z722,Z722⟩,Z2110,Z3196,(R Z5069 u84 84)⟩,⟨⟨(R u86 Z1051 86),Z7355,(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2361,Z3465,(R Z5295 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6150 u44 44) u108 108),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z7800,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R u113 Z2623 113),Z3874⟩,⟨⟨Z512,(R (R Z6843 u44 44) u108 108),Z512,Z512⟩,Z1937,(R Z2910 u88 88),(R Z4478 u102 102)⟩,⟨⟨(R u79 Z757 79),(R (R Z7163 u44 44) u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2154,(R u127 Z3250 127),(R Z5158 u102 102)⟩,⟨⟨Z1168,(R Z7494 u88 88),Z1168,Z1168⟩,Z2393,Z3547,(R Z5460 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5470 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1181,(R Z7515 u88 88),Z1181,Z1181⟩,(R u63 (R u15 Z2411 15) 63),Z3589⟩,⟨⟨Z256,Z6283,Z256,Z256⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7823 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2635 113),Z3880⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6865,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1950 u54 54),(R u113 Z2940 113),Z4510⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z7180 u82 82),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,Z2170,(R u127 Z3257 127),Z5191⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5716 u96 96) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1267 90),(R Z7551 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R Z2502 u108 108),Z3671⟩,⟨⟨(R Z349 u72 72),(R (R Z6550 u44 44) u108 108),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2713 49),Z4158⟩,⟨⟨(R u79 Z646 79),(R Z6918 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2030,(R u90 Z2998 90),(R Z4596 u102 102)⟩,⟨⟨(R Z887 u22 22),(R Z7249 u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2300,(R u127 Z3298 127),(R Z5255 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5771 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1447,(R (R Z7707 u44 44) u108 108),Z1447,Z1447⟩,(R u113 Z2531 113),Z3760⟩,⟨⟨(R u1 Z426 1),(R (R Z6686 u44 44) u108 108),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1812 u100 100),Z2806,(R (R Z4246 u84 84) u124 124)⟩,⟨⟨Z702,(R (R Z6996 u44 44) u108 108),Z702,Z702⟩,(R u8 Z2048 8),(R u63 Z3128 63),Z4706⟩,⟨⟨Z980,(R Z7307 u88 88),Z980,Z980⟩,Z2348,Z3399,(R (R (R Z5275 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5998,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1503,Z7750,Z1503,Z1503⟩,(R u113 Z2569 113),Z3832⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z6796 u88 88),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,Z1897,(R u127 Z2850 127),Z4366⟩,⟨⟨(R u15 Z741 15),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2133,(R u118 Z3211 118),(R Z5115 u91 91)⟩,⟨⟨(R u118 (R u86 Z1111 86) 118),(R (R Z7378 u44 44) u108 108),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,Z2366,Z3493,(R (R Z5305 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5653 u96 96) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1190 8),(R Z7524 u88 88),(R u8 Z1190 8),(R u8 Z1190 8)⟩,(R u127 (R u79 Z2437 79) 127),Z3613⟩,⟨⟨(R u86 Z281 86),(R Z6359 u88 88),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1628 u28 28),(R (R Z7833 u44 44) u108 108),(R Z1628 u28 28),(R Z1628 u28 28)⟩,Z2664,Z3915⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z6875 u44 44) u108 108),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z2001,(R u113 Z2952 113),(R Z4524 u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z7192 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2184 u108 108),(R u63 Z3265 63),(R (R Z5213 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5735 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u49 Z2509 49),Z3680⟩,⟨⟨(R u8 Z372 8),Z6578,(R u8 Z372 8),(R u8 Z372 8)⟩,Z1736,(R u118 (R u113 Z2731 113) 118),Z4176⟩,⟨⟨(R u79 Z660 79),Z6929,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u8 Z2034 8),(R u63 Z3025 63),(R Z4618 u102 102)⟩,⟨⟨Z922,(R Z7256 u82 82),Z922,Z922⟩,Z2327,Z3320,(R (R (R Z5259 u84 84) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5792 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1470,(R (R Z7723 u44 44) u108 108),Z1470,Z1470⟩,(R u113 Z2535 113),Z3764⟩,⟨⟨(R u65 Z441 65),(R (R Z6726 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1819,(R u63 Z2815 63),(R Z4326 u96 96)⟩,⟨⟨Z710,Z7002,Z710,Z710⟩,(R (R (R Z2078 u72 72) u100 100) u102 102),(R u127 Z3162 127),(R Z5061 u84 84)⟩,⟨⟨Z989,(R (R (R Z7315 u44 44) u88 88) u108 108),Z989,Z989⟩,Z2352,Z3451,(R (R Z5280 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6026,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z7760 u44 44) u108 108),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u113 Z2575 113),Z3860⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z6802 u88 88),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,Z1925,(R Z2881 u54 54),(R Z4438 u91 91)⟩,⟨⟨(R u79 Z745 79),(R Z7094 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2141,(R u118 Z3223 118),(R (R Z5138 u96 96) u100 100)⟩,⟨⟨Z1129,(R Z7404 u88 88),Z1129,Z1129⟩,Z2377,Z3500,(R (R Z5310 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1201 8),(R Z7530 u88 88),(R u8 Z1201 8),(R u8 Z1201 8)⟩,Z2454,Z3617⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R Z6390 u88 88),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1659,(R (R Z7845 u44 44) u108 108),Z1659,Z1659⟩,Z2670,Z4130⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z6896 u44 44) u108 108),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z2007,(R u113 Z2958 113),(R Z4538 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7207 u82 82) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2212 u44 44),(R u63 Z3269 63),(R Z5219 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5753 u100 100) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z7689,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,(R u49 Z2518 49),Z3722⟩,⟨⟨(R u8 Z377 8),(R (R Z6610 u44 44) u108 108),(R u8 Z377 8),(R u8 Z377 8)⟩,(R (R Z1761 u100 100) u102 102),(R u113 Z2743 113),(R Z4206 u84 84)⟩,⟨⟨Z689,(R Z6952 u88 88),Z689,Z689⟩,(R u8 Z2040 8),Z3073,Z4638⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R Z7268 u82 82),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,Z2338,Z3335,(R (R Z5265 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5814 u102 102) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1492,(R (R Z7736 u44 44) u108 108),Z1492,Z1492⟩,(R u113 Z2540 113),Z3793⟩,⟨⟨(R u65 Z450 65),(R Z6757 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1825,(R u63 Z2826 63),Z4338⟩,⟨⟨Z719,Z7012,Z719,Z719⟩,(R (R (R Z2082 u72 72) u100 100) u102 102),(R u127 Z3166 127),(R Z5066 u84 84)⟩,⟨⟨(R Z1045 u22 22),Z7346,(R Z1045 u22 22),(R Z1045 u22 22)⟩,Z2358,Z3458,(R (R Z5284 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6110,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1534 86),(R (R Z7788 u44 44) u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2606 49),Z3866⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R Z6834 u44 44) u108 108),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,Z1931,(R u118 Z2896 118),(R Z4470 u96 96)⟩,⟨⟨(R u79 Z750 79),(R (R Z7147 u44 44) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2145,(R u63 Z3247 63),(R Z5150 u100 100)⟩,⟨⟨Z1153,(R (R Z7448 u44 44) u108 108),Z1153,Z1153⟩,Z2386,Z3522,(R (R Z5454 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5709 u96 96) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1247,(R Z7542 u88 88),Z1247,Z1247⟩,Z2478,Z3639⟩,⟨⟨(R u79 Z341 79),Z6510,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2696 u84 84) u100 100),(R Z4148 u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z6909 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2025,Z2976,(R (R Z4548 u96 96) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7217 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2238 u108 108),(R u63 Z3273 63),(R (R Z5248 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5759 u100 100) u102 102) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,Z7698,Z1355,Z1355⟩,(R u113 Z2527 113),Z3741⟩,⟨⟨(R u1 Z411 1),Z6662,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1772,(R u118 (R u86 Z2792 86) 118),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨Z693,(R (R Z6987 u44 44) u108 108),Z693,Z693⟩,Z2044,(R (R Z3096 u28 28) u44 44),Z4660⟩,⟨⟨Z973,(R (R (R Z7278 u44 44) u82 82) u108 108),Z973,Z973⟩,Z2343,Z3380,(R (R Z5269 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5970,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1496,(R (R Z7743 u44 44) u108 108),Z1496,Z1496⟩,(R u49 Z2549 49),Z3826⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z6774 u44 44) u108 108),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,Z1834,(R u127 Z2841 127),Z4354⟩,⟨⟨Z723,Z7019,Z723,Z723⟩,Z2112,(R Z3198 u54 54),(R Z5070 u84 84)⟩,⟨⟨(R u86 Z1052 86),(R (R Z7357 u44 44) u108 108),(R u86 Z1052 86),(R u86 Z1052 86)⟩,Z2362,Z3467,(R (R Z5296 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6194 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1546 86),(R (R Z7808 u44 44) u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2624 113),Z3875⟩,⟨⟨(R u15 Z525 15),(R (R Z6851 u44 44) u108 108),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1939,Z2912,Z4482⟩,⟨⟨Z758,(R (R Z7164 u44 44) u108 108),Z758,Z758⟩,Z2155,(R u127 Z3252 127),(R Z5164 u102 102)⟩,⟨⟨(R Z1176 u88 88),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2395 u102 102),Z3553,(R Z5461 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1187,(R (R (R Z7517 u44 44) u88 88) u108 108),Z1187,Z1187⟩,(R u63 (R u15 Z2417 15) 63),Z3595⟩,⟨⟨(R u8 Z260 8),Z6310,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7824 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2636 113),Z3881⟩,⟨⟨(R u79 Z551 79),Z6866,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1977,(R u113 Z2943 113),(R (R Z4516 u96 96) u100 100)⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R Z7181 u82 82),(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,Z2172,(R u127 Z3259 127),(R Z5210 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5721 u96 96) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1268 90),(R Z7556 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R Z2503 u108 108),Z3672⟩,⟨⟨(R u8 Z365 8),Z6558,(R u8 Z365 8),(R u8 Z365 8)⟩,Z1712,(R u49 Z2718 49),Z4160⟩,⟨⟨(R u79 Z647 79),Z6922,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2031,(R u90 Z3010 90),(R Z4604 u102 102)⟩,⟨⟨(R Z888 u26 26),(R Z7250 u82 82),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2316,(R (R Z3316 u96 96) u124 124),(R (R Z5256 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5773 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1452,(R (R Z7713 u44 44) u108 108),Z1452,Z1452⟩,(R u113 Z2532 113),Z3761⟩,⟨⟨(R u65 Z434 65),Z6706,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1813 u100 100),(R u63 Z2808 63),(R Z4250 u84 84)⟩,⟨⟨Z704,Z6997,Z704,Z704⟩,(R u8 Z2049 8),(R u63 Z3140 63),Z4710⟩,⟨⟨Z982,(R Z7309 u88 88),Z982,Z982⟩,Z2349,Z3417,(R (R Z5276 u84 84) u100 100)⟩⟩,⟨⟨⟨Z194,Z6006,Z194,Z194⟩,⟨Z1504,Z7751,Z1504,Z1504⟩,(R u113 Z2570 113),Z3847⟩,⟨⟨(R u76 Z489 76),(R Z6798 u88 88),(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1918 u102 102),(R u127 Z2852 127),(R Z4422 u91 91)⟩,⟨⟨(R u79 Z742 79),(R Z7054 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2134,(R u118 Z3214 118),(R Z5128 u100 100)⟩,⟨⟨(R u118 (R u86 Z1112 86) 118),Z7380,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,Z2367,Z3495,(R Z5306 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5656 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1192 8),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u8 Z1192 8),(R u8 Z1192 8)⟩,(R u127 (R u79 Z2443 79) 127),Z3614⟩,⟨⟨(R u86 Z290 86),(R Z6362 u88 88),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1629 u28 28),(R (R Z7834 u44 44) u108 108),(R Z1629 u28 28),(R Z1629 u28 28)⟩,Z2665,Z3927⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z6877 u44 44) u108 108),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z2002,(R u113 Z2953 113),(R Z4528 u96 96)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z7202 u82 82) u88 88),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R Z2185 u108 108),(R u63 Z3266 63),(R Z5214 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5737 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z7561 u88 88),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,(R u49 Z2510 49),Z3684⟩,⟨⟨(R u8 Z374 8),(R (R Z6582 u44 44) u108 108),(R u8 Z374 8),(R u8 Z374 8)⟩,Z1737,(R u118 (R u113 Z2732 113) 118),Z4186⟩,⟨⟨Z669,(R (R Z6941 u44 44) u108 108),Z669,Z669⟩,Z2036,(R u127 Z3056 127),Z4624⟩,⟨⟨Z926,(R (R (R Z7260 u44 44) u82 82) u108 108),Z926,Z926⟩,Z2328,Z3324,(R (R Z5260 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5798 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1471,(R (R Z7724 u44 44) u108 108),Z1471,Z1471⟩,(R u113 Z2536 113),Z3765⟩,⟨⟨(R u65 Z446 65),Z6727,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1821,(R u63 Z2820 63),(R Z4328 u96 96)⟩,⟨⟨Z712,(R (R Z7004 u44 44) u108 108),Z712,Z712⟩,(R (R (R Z2079 u72 72) u100 100) u102 102),(R u127 Z3163 127),(R (R Z5062 u84 84) u96 96)⟩,⟨⟨(R Z992 u28 28),(R Z7317 u88 88),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2353,Z3452,(R (R Z5281 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z7762 u44 44) u108 108),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,Z2594,Z3861⟩,⟨⟨(R u76 Z498 76),(R (R Z6813 u44 44) u108 108),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1926,(R Z2883 u54 54),(R Z4444 u91 91)⟩,⟨⟨(R u79 Z747 79),(R (R Z7102 u44 44) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2142,Z3226,(R Z5141 u96 96)⟩,⟨⟨Z1130,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1130,Z1130⟩,Z2378,Z3510,(R Z5311 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5704,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1202 8),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u8 Z1202 8),(R u8 Z1202 8)⟩,(R Z2475 u44 44),Z3618⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z6414,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7847 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2671,(R Z4138 u91 91)⟩,⟨⟨Z618,(R Z6901 u82 82),Z618,Z618⟩,Z2009,Z2961,(R Z4540 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7208 u82 82) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2229,(R u63 Z3270 63),(R (R Z5220 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5754 u100 100) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z7690,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,(R u49 Z2524 49),Z3733⟩,⟨⟨(R u8 Z378 8),(R (R Z6636 u44 44) u108 108),(R u8 Z378 8),(R u8 Z378 8)⟩,(R Z1763 u102 102),(R u113 Z2745 113),(R (R Z4209 u84 84) u96 96)⟩,⟨⟨Z690,(R Z6953 u88 88),Z690,Z690⟩,Z2041,Z3082,Z4646⟩,⟨⟨(R Z966 u84 84),(R Z7269 u82 82),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2339,Z3352,(R (R (R Z5266 u84 84) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1493,Z7737,Z1493,Z1493⟩,(R u49 Z2543 49),Z3794⟩,⟨⟨(R u65 Z452 65),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1828,(R u127 Z2834 127),Z4342⟩,⟨⟨Z720,Z7013,Z720,Z720⟩,Z2084,Z3175,(R Z5067 u84 84)⟩,⟨⟨(R Z1046 u22 22),(R (R Z7348 u44 44) u108 108),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2359,Z3460,(R (R Z5290 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6114 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1535 86),(R (R Z7798 u44 44) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2621 113),Z3868⟩,⟨⟨(R u90 Z502 90),Z6836,(R u90 Z502 90),(R u90 Z502 90)⟩,Z1933,(R u118 Z2897 118),(R Z4472 u96 96)⟩,⟨⟨(R u79 Z751 79),(R (R Z7153 u44 44) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2146,(R u127 Z3248 127),(R Z5153 u100 100)⟩,⟨⟨Z1154,(R (R Z7469 u44 44) u108 108),Z1154,Z1154⟩,Z2387,Z3525,(R (R Z5455 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5710 u96 96) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1248,(R (R (R Z7547 u44 44) u88 88) u108 108),Z1248,Z1248⟩,(R Z2479 u44 44),Z3641⟩,⟨⟨(R u79 Z343 79),(R (R Z6514 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z4152 u100 100)⟩,⟨⟨(R u15 Z631 15),(R Z6910 u82 82),(R u15 Z631 15),(R u15 Z631 15)⟩,Z2027,Z2977,(R Z4550 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7241 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2240 u108 108),(R u63 Z3274 63),(R (R Z5249 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5760 u100 100) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,(R (R Z7700 u44 44) u108 108),Z1356,Z1356⟩,(R u113 Z2528 113),Z3756⟩,⟨⟨(R u1 Z414 1),Z6670,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1788,(R u118 (R u86 Z2794 86) 118),(R (R Z4218 u84 84) u102 102)⟩,⟨⟨Z694,Z6992,Z694,Z694⟩,(R u8 Z2045 8),Z3124,Z4664⟩,⟨⟨Z974,(R (R (R Z7283 u44 44) u82 82) u108 108),Z974,Z974⟩,Z2344,Z3393,(R (R Z5272 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u8 Z154 8),Z5978,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1497,Z7744,Z1497,Z1497⟩,(R u49 Z2550 49),Z3829⟩,⟨⟨(R Z484 u26 26),Z6776,(R Z484 u26 26),(R Z484 u26 26)⟩,Z1837,(R u127 Z2846 127),Z4358⟩,⟨⟨(R u15 Z728 15),(R (R Z7027 u44 44) u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2121,(R Z3201 u54 54),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u86 Z1053 86),Z7359,(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2363,Z3488,(R Z5297 u84 84)⟩⟩,⟨⟨⟨Z244,(R (R (R Z6214 u44 44) u82 82) u108 108),Z244,Z244⟩,⟨Z1553,(R (R Z7809 u44 44) u108 108),Z1553,Z1553⟩,(R u113 Z2632 113),Z3877⟩,⟨⟨(R u15 Z531 15),Z6856,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1942,(R u49 Z2920 49),Z4488⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R (R Z7166 u44 44) u108 108),(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,Z2156,(R u127 Z3253 127),Z5174⟩,⟨⟨(R Z1177 u88 88),(R Z7512 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2398 u102 102),Z3559,(R (R Z5462 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5599 u91 91) u96 96) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1188 8),(R Z7519 u88 88),(R u8 Z1188 8),(R u8 Z1188 8)⟩,(R u63 (R u15 Z2420 15) 63),Z3596⟩,⟨⟨(R u8 Z262 8),Z6314,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7826 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2645,Z3885⟩,⟨⟨(R u79 Z556 79),(R (R Z6869 u44 44) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1978,(R u113 Z2946 113),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2179,(R u127 Z3261 127),(R (R Z5211 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5722 u96 96) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u91 91),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z1287 u91 91),(R Z1287 u91 91)⟩,Z2504,Z3675⟩,⟨⟨(R u8 Z366 8),Z6566,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1723,(R u49 Z2719 49),Z4164⟩,⟨⟨(R u79 Z648 79),Z6925,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2032,(R Z3012 u124 124),(R Z4606 u102 102)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z7252 u44 44) u82 82) u108 108),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2319,Z3317,(R Z5257 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5783 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1464,Z7715,Z1464,Z1464⟩,(R u113 Z2533 113),Z3762⟩,⟨⟨(R u65 Z437 65),Z6721,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1814 u100 100),(R u63 Z2811 63),(R Z4318 u91 91)⟩,⟨⟨Z706,Z6998,Z706,Z706⟩,(R u8 Z2050 8),(R u127 Z3153 127),Z4718⟩,⟨⟨Z983,(R Z7312 u88 88),Z983,Z983⟩,Z2350,Z3418,(R (R Z5277 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6010 u44 44) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1510,(R (R Z7754 u44 44) u108 108),Z1510,Z1510⟩,(R u118 (R u113 Z2572 113) 118),Z3848⟩,⟨⟨(R u90 Z491 90),(R Z6799 u88 88),(R u90 Z491 90),(R u90 Z491 90)⟩,(R Z1920 u102 102),Z2859,(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u79 Z743 79),(R Z7088 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2135,(R u118 Z3217 118),Z5131⟩,⟨⟨(R u118 (R u86 Z1122 86) 118),(R (R Z7389 u44 44) u108 108),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,Z2368,Z3496,(R (R Z5308 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5660 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1199 8),(R Z7527 u88 88),(R u8 Z1199 8),(R u8 Z1199 8)⟩,(R u127 (R u79 Z2446 79) 127),Z3615⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z6378 u88 88),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1630,(R (R Z7836 u44 44) u108 108),Z1630,Z1630⟩,Z2666,(R Z3930 u96 96)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z6891,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z2003,(R u113 Z2955 113),(R Z4532 u96 96)⟩,⟨⟨Z811,(R (R Z7204 u82 82) u88 88),Z811,Z811⟩,(R Z2186 u108 108),(R u63 Z3267 63),(R Z5215 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5750 u96 96) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1321 90),(R (R Z7592 u44 44) u108 108),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 Z2511 49),Z3686⟩,⟨⟨(R u8 Z375 8),Z6586,(R u8 Z375 8),(R u8 Z375 8)⟩,(R (R Z1759 u100 100) u102 102),(R u118 (R u113 Z2733 113) 118),(R Z4194 u84 84)⟩,⟨⟨Z671,(R Z6949 u88 88),Z671,Z671⟩,(R u8 Z2037 8),(R u127 Z3061 127),Z4630⟩,⟨⟨Z940,(R Z7265 u82 82),Z940,Z940⟩,Z2329,Z3325,(R (R Z5261 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5801 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1490,(R (R Z7726 u44 44) u108 108),Z1490,Z1490⟩,(R u113 Z2537 113),Z3773⟩,⟨⟨(R u65 Z447 65),(R (R Z6743 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1822,(R u63 Z2821 63),(R Z4330 u100 100)⟩,⟨⟨Z715,Z7009,Z715,Z715⟩,(R (R Z2080 u72 72) u102 102),(R u127 Z3164 127),(R (R Z5063 u84 84) u100 100)⟩,⟨⟨Z1023,(R Z7319 u88 88),Z1023,Z1023⟩,Z2356,Z3455,(R (R Z5282 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6066,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1532 90),Z7767,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u49 Z2597 49),Z3863⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z6830,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,Z1928,(R u118 Z2886 118),(R Z4458 u91 91)⟩,⟨⟨(R u79 Z748 79),(R (R Z7123 u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2143,(R u63 Z3234 63),(R Z5145 u96 96)⟩,⟨⟨Z1141,Z7412,Z1141,Z1141⟩,Z2381,Z3517,(R (R Z5312 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1204 u22 22),(R Z7535 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,(R Z2476 u44 44),Z3619⟩,⟨⟨(R u15 Z320 15),(R (R Z6430 u44 44) u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2694 u100 100) u124 124),Z4142⟩,⟨⟨(R u15 Z620 15),(R (R Z6903 u82 82) u88 88),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2010,Z2965,(R Z4542 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2236 u108 108),(R u63 Z3271 63),(R Z5221 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5757 u100 100) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z7692 u44 44) u108 108),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,(R u113 Z2525 113),Z3735⟩,⟨⟨(R u8 Z379 8),(R (R Z6654 u44 44) u108 108),(R u8 Z379 8),(R u8 Z379 8)⟩,Z1765,(R u118 (R u86 Z2783 86) 118),(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z691,(R (R (R Z6954 u44 44) u88 88) u108 108),Z691,Z691⟩,Z2042,(R Z3093 u28 28),Z4652⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z7273 u44 44) u82 82) u108 108),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2341,Z3357,(R (R Z5267 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5919,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1494,Z7741,Z1494,Z1494⟩,(R u49 Z2544 49),Z3800⟩,⟨⟨Z459,(R Z6761 u82 82),Z459,Z459⟩,Z1830,(R u127 Z2837 127),Z4344⟩,⟨⟨Z721,(R (R Z7017 u44 44) u108 108),Z721,Z721⟩,Z2108,Z3177,(R Z5068 u84 84)⟩,⟨⟨(R Z1048 u22 22),Z7354,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2360,Z3464,(R Z5294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6134,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z7799,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R u113 Z2622 113),Z3873⟩,⟨⟨(R u90 Z504 90),Z6841,(R u90 Z504 90),(R u90 Z504 90)⟩,Z1935,(R u118 Z2899 118),(R Z4474 u100 100)⟩,⟨⟨(R u79 Z752 79),(R (R Z7158 u44 44) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2153,(R u127 Z3249 127),(R Z5156 u100 100)⟩,⟨⟨Z1167,(R Z7490 u88 88),Z1167,Z1167⟩,Z2390,Z3536,(R Z5457 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5713 u96 96) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1257 u26 26),(R Z7548 u88 88),(R Z1257 u26 26),(R Z1257 u26 26)⟩,Z2494,Z3642⟩,⟨⟨(R u79 Z344 79),Z6534,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z4154 u102 102)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2028,(R Z2990 u26 26),(R Z4552 u96 96)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z7243 u44 44) u82 82) u108 108),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2241,(R u127 Z3292 127),(R Z5251 u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5764 u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1357,Z7702,Z1357,Z1357⟩,(R u113 Z2529 113),Z3758⟩,⟨⟨(R u1 Z415 1),(R (R Z6674 u44 44) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1789,(R u118 (R u86 Z2797 86) 118),(R Z4238 u84 84)⟩,⟨⟨Z695,Z6993,Z695,Z695⟩,(R u8 Z2046 8),(R u63 Z3126 63),Z4672⟩,⟨⟨Z976,(R (R (R Z7284 u44 44) u82 82) u108 108),Z976,Z976⟩,Z2345,Z3395,(R (R Z5273 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5990,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1499,Z7745,Z1499,Z1499⟩,(R u49 Z2551 49),Z3830⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z6788 u44 44) u108 108),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,Z1873,(R u127 Z2847 127),Z4360⟩,⟨⟨(R u15 Z732 15),(R (R Z7028 u44 44) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2130,(R Z3203 u54 54),(R Z5072 u84 84)⟩,⟨⟨(R u86 Z1057 86),Z7370,(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2364,Z3489,(R Z5302 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z6222 u82 82),Z247,Z247⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7812,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2633 113),Z3878⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z6858 u44 44) u108 108),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z1945 u54 54),(R u49 Z2921 49),Z4498⟩,⟨⟨(R u15 Z761 15),(R (R Z7174 u82 82) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2167,(R u127 Z3254 127),Z5177⟩,⟨⟨(R Z1179 u88 88),(R Z7513 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2399 u102 102),Z3561,(R (R Z5464 u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15845 ok15845)
