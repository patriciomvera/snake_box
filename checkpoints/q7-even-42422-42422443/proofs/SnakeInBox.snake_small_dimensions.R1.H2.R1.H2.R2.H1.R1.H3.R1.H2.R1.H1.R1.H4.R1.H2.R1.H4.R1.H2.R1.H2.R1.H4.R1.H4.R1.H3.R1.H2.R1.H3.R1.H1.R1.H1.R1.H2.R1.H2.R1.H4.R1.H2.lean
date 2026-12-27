import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s37615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 1062960569982451786) (lf 57349)) (node (lf 10994736881380184383498) (lf 1135017065582231576) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 113813078204559) (lf 864791189650931766) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 6789167505832317108232) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (node (lf 3825639445) (lf 7600977378459460927516) (lf 3825639445) (lf 3825639445)) (node (lf 119311441649815) (lf 1117004865827668044) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 828753594659684364) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856939) (lf 119859250413626) (lf 16845856939) (lf 16845856939)) (node (lf 8389369933) (lf 129757338238988) (lf 8389369933) (lf 8389369933)) (node (lf 1056887) (lf 9002812830075578630164) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 981870486713761816) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 918839882200645676) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1004413780866187334) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 972870984980430890) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1098997064119681112) (lf 1335443)) (node (lf 11142328850567594819598) (lf 136347495596056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 630801) (lf 8043708259921224646714) (lf 630801) (lf 630801)) (node (lf 7718199347) (lf 7305739390291907379208) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017446539126980612) (lf 10940022812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 9150666037728258162766) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554745) (lf 909824986230177804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659591) (lf 927820693310373904) (lf 5838659591) (lf 5838659591)) (node (lf 1135012671697354908) (lf 117661166649416) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1827023) (lf 1004396186532397094) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 8117513229723985657876) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 16107044888) (lf 1564815) (lf 1564815)) (node (lf 14564270279) (lf 927853678659469356) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 1004421478253002834) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 4764917767) (lf 4764917767)) (node (lf 131954281660560) (lf 105563585773596) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438002440724053245970) (lf 963875879145603136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306044981) (lf 7969903241739952013320) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892968591) (lf 16644333688) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 98967723868206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644776136) (lf 122604673400840) (lf 16644776136) (lf 16644776136)) (node (lf 8255135803) (lf 945866977925742604) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 864770298930003984) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 138552290541646) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 1062954526560845862) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 8707628905994274553894) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329809) (lf 819754091852234776) (lf 12953329809) (lf 12953329809)) (node (lf 113813212455051) (lf 1117012562409111596) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824881924623630630988) (lf 134155384815720) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457327) (lf 7969903268128231079992) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 133602810945683) (lf 7084333436405832597532) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135158293) (lf 927851480038883400) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498612) (lf 9003001974662858768392) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013707411) (lf 918813493921251344) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 136351522422836) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1098953083654234120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 1098999263142838284) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 18143888187405) (lf 9298086833846011674640) (lf 18143888187405) (lf 18143888187405)) (node (lf 15302492292) (lf 864786790262095916) (lf 15302492292) (lf 15302492292)) (node (lf 16443613413) (lf 1004423675128807474) (lf 16443613413) (lf 16443613413)) (node (lf 3457287) (lf 1098969576328986662) (lf 3457287) (lf 3457287))) (node (node (lf 1324114369164140550) (lf 1116992771199516696) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59928551710733) (lf 8855301945472603127860) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416012) (lf 6272559592575707807752) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3350935) (lf 1098979471933636664) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3244369) (lf 8707836095766389784658) (lf 155655)) (node (lf 837765199679471754) (lf 981896874993221656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998018190) (lf 7896107283534492270646) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211049) (lf 7969759126551875895304) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 12416622771) (lf 9298077833243826683932) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 8855419052257054507084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 91266444738572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371454885892) (lf 112159850332176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953542837) (lf 109964048269376) (lf 12953542837) (lf 12953542837)) (node (lf 68725718556701) (lf 1004396185324437524) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7969822183543728963604) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 360472) (lf 1319067) (lf 1319067)) (node (lf 1035945575462789254) (lf 981890277923356716) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282160193960349040712) (lf 1004423676470984774) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522841) (lf 8707854088174666743850) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 9003074078436385194076) (lf 1409359877)) (node (lf 11745419407) (lf 1117010363385823256) (lf 11745419407) (lf 11745419407)) (node (lf 7583899665) (lf 7600959383852160712768) (lf 7583899665) (lf 7583899665)) (node (lf 16443662515) (lf 8117396129536604045320) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 12214255660) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 1117010363385823316) (lf 5973385241) (lf 5973385241)) (node (lf 136905641107641) (lf 891813885987192844) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 1116971880478507024) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 138551887888456) (lf 532543) (lf 532543)) (node (lf 1585337443753328672) (lf 1004403883113906214) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067577) (lf 8117540251321749930004) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830105) (lf 100059182366744) (lf 2214830105) (lf 2214830105)) (node (lf 118760746303624) (lf 1117004865827602476) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250187) (lf 1099000918718709842) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 9002983983354093436978) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 32439284441139) (lf 10469670940) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 1135012667535818816) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 9002920909869565952008) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957193) (lf 900818892459933748) (lf 1140957193) (lf 1140957193)) (node (lf 31339772813337) (lf 131953073193006) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278171) (lf 860278797419986952) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 1062960569982205964) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 7527172381168909221904) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 16643981396) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 860288695306485802) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 7453313359374526644262) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1466531) (lf 918833285130780696) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 819750795330633774) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824868412175078228012) (lf 765686706262343688) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227955) (lf 9002920936257845018680) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205143287027277828) (lf 3178869) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133603213598867) (lf 819740899725983772) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 9298086864632337252424) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 765693303332175884) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 981863889643962384) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475188) (lf 112162400469046) (lf 136351858475188) (lf 136351858475188)) (node (lf 6241869909) (lf 122606686879756) (lf 6241869909) (lf 6241869909)) (node (lf 16980599029) (lf 6789149498030877360148) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875817996) (lf 1116971880478834704) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834057990151) (lf 900818886352863276) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 1099000916571226162) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 9002812842170206535722) (lf 3326217) (lf 3326217))) (node (node (lf 127005875298439) (lf 927847081589604376) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 918833285667848244) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 7453151213295266594824) (lf 7584211047) (lf 7584211047)) (node (lf 3506497) (lf 945864780378947654) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 9003002015344788996178) (lf 1138821)) (node (lf 8633913991695749628042) (lf 113255335444504) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302231057) (lf 9150512902146787754038) (lf 5302231057) (lf 5302231057)) (node (lf 16175194349) (lf 6789203534629336137736) (lf 16175194349) (lf 16175194349))) (node (node (lf 42333143932939) (lf 3408255) (lf 42333143932939) (lf 42333143932939)) (node (lf 16443154611) (lf 9298086840443081441308) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 963883575726997582) (lf 1777753) (lf 1777753)) (node (lf 70926621122617) (lf 891806189405683724) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85771907383428) (lf 119856431841296) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980074677) (lf 117660629778496) (lf 16980074677) (lf 16980074677)) (node (lf 139103053652125) (lf 1004418175557320724) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 9002839851673342902292) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 12482723864) (lf 1826977) (lf 1826977)) (node (lf 4899528713) (lf 918844280247222316) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 7305739413381651562546) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (node (lf 8781505959233624260750) (lf 1135026961187029016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 8855355995265201438784) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 7453376393276635529224) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 13423108168) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669463) (lf 13690830892) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 1117024657037197396) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 101162049536012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31337759301653) (lf 7600869285471334072336) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 119860458373196) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 1004413778718703654) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 990873288862040084) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 113254932512792) (lf 2214797329) (lf 2214797329)) (node (lf 50032947060747) (lf 1117005965339246636) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941613) (lf 1062968272133914712) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 9003074055346641010738) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 63225878454323) (lf 136349911810076) (lf 63225878454323) (lf 63225878454323)) (node (lf 133055269986450) (lf 8855419045659984740416) (lf 133055269986450) (lf 133055269986450)) (node (lf 139104664576181) (lf 8707809033486695284744) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87970662170760) (lf 1117010366271782998) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136281) (lf 105565196386356) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191309338) (lf 1004413776705437704) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 1062964968028782604) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 7600977371862391160848) (lf 12550627475) (lf 12550627475)) (node (lf 15369609417) (lf 138552827412566) (lf 15369609417) (lf 15369609417)) (node (lf 1089999768121016482) (lf 1004423674591936554) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3219847) (lf 828753597881057318) (lf 3219847) (lf 3219847))) (node (node (lf 160535408902148) (lf 981883680853491736) (lf 160535408902148) (lf 160535408902148)) (node (lf 1053955576194228362) (lf 963865983540953134) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104127639757) (lf 909801896485683208) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424567) (lf 8117540271112959230008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 3342709) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061900174174208146) (lf 8043645193033766928412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 9150548940839411433544) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 909808493555515404) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 131953610063926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68725718605909) (lf 122607894986764) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050869) (lf 7969759133148945661972) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832345243) (lf 8855419019271705673744) (lf 14832345243) (lf 14832345243)) (node (lf 98531217785703672605851654) (lf 1080962874132037676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 972882535221231672) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 8707691958588081111082) (lf 3260685) (lf 3260685))) (node (node (lf 1035927981061849222) (lf 1080969471201902616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906611405) (lf 8855364995867386429492) (lf 15906611405) (lf 15906611405)) (node (lf 7449731119) (lf 666607518621007880) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 8707854103567829532742) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 990910672257384536) (lf 1204359)) (node (lf 7315234829) (lf 1117005965339246616) (lf 7315234829) (lf 7315234829)) (node (lf 647185) (lf 864793388674187322) (lf 647185) (lf 647185)) (node (lf 7986913395) (lf 7969795155348894924808) (lf 7986913395) (lf 7986913395))) (node (node (lf 24740957888517) (lf 10939924496) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702591025301) (lf 1134992876326518812) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 1135020364117213262) (lf 48934106603545) (lf 48934106603545)) (node (lf 66527500640313) (lf 93465468026892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 98966516703364) (lf 837748699420786704) (lf 98966516703364) (lf 98966516703364)) (node (lf 16980123805) (lf 138551351017536) (lf 16980123805) (lf 16980123805)) (node (lf 1135028616763637916) (lf 122605479460884) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056383) (lf 909808495569223700) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 13825064984) (lf 1826971) (lf 1826971)) (node (lf 7047159881) (lf 981894675969933356) (lf 7047159881) (lf 7047159881)) (node (lf 8255266891) (lf 122609103339594) (lf 8255266891) (lf 8255266891)) (node (lf 3408159) (lf 8707691962986127622194) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 16174817425) (lf 95667980976156) (lf 16174817425) (lf 16174817425)) (node (lf 50033618214931) (lf 8043708263219759530048) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 891787499989942280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222795) (lf 1335380) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 14630469676) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376776) (lf 122606687084582) (lf 14564376776) (lf 14564376776)) (node (lf 2056315) (lf 990900775847247884) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846089) (lf 9150404794865009737744) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 13825114190) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 1004421475300212774) (lf 942147) (lf 942147)) (node (lf 8657969217) (lf 1098959680724336660) (lf 8657969217) (lf 8657969217))) (node (node (lf 270353) (lf 131948911886360) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 131948912214060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 122610311299164) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309867) (lf 8117459206319666413624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 927827290380140572) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610195) (lf 7600977402648716738632) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461493) (lf 8707836055084459556872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570207763) (lf 810727101253746704) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 12080283700) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 990866690986729480) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 1062968266563715084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 927820693713305616) (lf 14698373275) (lf 14698373275)) (node (lf 15302492360) (lf 136355548954736) (lf 15302492360) (lf 15302492360)) (node (lf 860261) (lf 1004411580500721714) (lf 860261) (lf 860261)) (node (lf 3293443) (lf 8707809049979369701414) (lf 3293443) (lf 3293443))) (node (node (lf 56628540203047) (lf 927841584031383576) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241755211) (lf 819754093865517108) (lf 6241755211) (lf 6241755211)) (node (lf 139104127590605) (lf 74773770108936) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359035) (lf 990893080071340088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576452) (lf 3449251) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339638579221) (lf 7600959364060951412764) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 8855365009061525962828) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130743) (lf 81370839941132) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 8043483056850111528976) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824107) (lf 109963645616186) (lf 12550824107) (lf 12550824107)) (node (lf 68725718605853) (lf 118760074313740) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 6789203541226405904404) (lf 16980549853) (lf 16980549853))) (node (node (lf 990879889489084564) (lf 85764859985944) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113812943986823) (lf 1116992771199516716) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 122607895380024) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 8707773023381373927466) (lf 3178773) (lf 3178773))) (node (node (lf 25841543503883) (lf 109956800512024) (lf 25841543503883) (lf 25841543503883)) (node (lf 7449731143) (lf 1135006070466052148) (lf 7449731143) (lf 7449731143)) (node (lf 16175194287) (lf 8117315064743311228936) (lf 16175194287) (lf 16175194287)) (node (lf 3342663) (lf 945866979402203210) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 1098989367538286666) (lf 90117)) (node (lf 102816082649227) (lf 927853678659469336) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 8855301946572114755638) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 7305676339897124077576) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3375485) (lf 5033517067) (lf 5033517067)) (node (lf 7852204085) (lf 918820091528314908) (lf 7852204085) (lf 7852204085)) (node (lf 135804116164807) (lf 1135019264605585484) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 891803990382395404) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 102264245534736) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845856923) (lf 131953878499386) (lf 16845856923) (lf 16845856923)) (node (lf 6241755165) (lf 134155384815628) (lf 6241755165) (lf 6241755165)) (node (lf 1007735) (lf 7305739396888977145876) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 1080949679992307736) (lf 188431) (lf 188431)) (node (lf 1035945575865450695) (lf 927847081589604396) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642313) (lf 1004418178912763974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408153) (lf 8707836073776157229098) (lf 3408153) (lf 3408153)))) (node (node (node (lf 729663413244969092) (lf 3490135) (lf 9003074076237361938520) (lf 729663413244969092)) (node (lf 11745452199) (lf 138546787287064) (lf 11745452199) (lf 11745452199)) (node (lf 7583932433) (lf 1080966172667183162) (lf 7583932433) (lf 7583932433)) (node (lf 16577896691) (lf 7453313342881852227592) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017453136398098442) (lf 1335340) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 93696104730989123407855638) (lf 9298275991627431346204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 9298239990318203011150) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775325369) (lf 97863514603532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 79170474704912) (lf 5838921751) (lf 5838921751)) (node (lf 138551351525532) (lf 119860189937736) (lf 138551351525532) (lf 138551351525532)) (node (lf 761945) (lf 860285396503117862) (lf 761945) (lf 761945)) (node (lf 1958079) (lf 945837292588253204) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 16643981336) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 112155823800364) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 1004423677276291154) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 9002956961756329164850) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 4765048839) (lf 4765048839)) (node (lf 131954281660560) (lf 109961632350236) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020455122562727954) (lf 981890277923520576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 8117477194329896861704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842263877932630150) (lf 16912769148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 109962840309806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 666607515869544456) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 972888576092618764) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 8855301925681393827856) (lf 3959660571) (lf 3959660571)) (node (lf 1581217) (lf 14362001492) (lf 1581217) (lf 1581217)) (node (lf 1876131) (lf 1062972118746890278) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 6789203551122010554406) (lf 17249018097) (lf 17249018097))) (node (node (lf 105563922071696) (lf 837768490630152216) (lf 105563922071696) (lf 105563922071696)) (node (lf 129207314784459) (lf 1135026961187029036) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630630956) (lf 1099008066416705644) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506479) (lf 8117477220718175928376) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619585683) (lf 6715425576528734748700) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 8043708267617806041160) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135041812513980596) (lf 1062924286098735112) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 927820693310210064) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 138550545711156) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029609626) (lf 1099000913752653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 129749620686860) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 963849490866536464) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 819754091852234796) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 122607492726834) (lf 1941733) (lf 1941733)) (node (lf 3178761) (lf 9003074048749571244070) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 927843783054671896) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628109) (lf 9150449850652492824628) (lf 7315628109) (lf 7315628109)) (node (lf 1135037413930598604) (lf 6567707497755597504520) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3375425) (lf 9003074058645175894072) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 9002984000946279481426) (lf 155659)) (node (lf 1053944579064422562) (lf 1080976068271767576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 9150503894947532996662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 8117333079141820743688) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740181) (lf 927827290783072284) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 9298140910026889052236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393785) (lf 1062940778772611084) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99516339626131) (lf 113259361976336) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953542813) (lf 112163071557696) (lf 12953542813) (lf 12953542813)) (node (lf 139103053766861) (lf 1004400583371014164) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 8117396136133673811988) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 11677319192) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442438) (lf 1080969471201902636) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13282196222757368004680) (lf 122608834904134) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375389) (lf 1062942977796407338) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73733) (lf 3490139) (lf 1099008059235991656) (lf 73733)) (node (lf 16040452263) (lf 1135024762163740696) (lf 16040452263) (lf 16040452263)) (node (lf 925713) (lf 900825484228100160) (lf 925713) (lf 925713)) (node (lf 16577880275) (lf 828737105206640648) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 12215148598) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 12482723884) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865737) (lf 1080983764853276756) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956054201) (lf 909828284765110284) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429642887) (lf 1134986279256424464) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 113263388508236) (lf 516155) (lf 516155)) (node (lf 843877) (lf 891817740720455718) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 972858890352525332) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 105557411594264) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1135019264605519916) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 990910678095855704) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 9003001997752602951730) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 30240126951443) (lf 117658213859356) (lf 30240126951443) (lf 30240126951443)) (node (lf 133605092909203) (lf 8043744292016778559552) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 7969939270536971042824) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035172900632860393480) (lf 927840490224205876) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 136351119769646) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 1004393985495842824) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 1098989367538040844) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 7600959357463881646096) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 16912449620) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1004411579963850794) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7748461264554416341030) (lf 3162371) (lf 3162371))) (node (node (lf 6778429485) (lf 927840484519739416) (lf 6778429485) (lf 6778429485)) (node (lf 129206509461643) (lf 864786791604420654) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623227781164) (lf 801715503818178568) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3309875) (lf 7969939296925250109496) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110510650499207) (lf 3195253) (lf 110510650499207) (lf 110510650499207)) (node (lf 6863008549520194945170) (lf 7600923335263932383260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711230546) (lf 963880277192114248) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8121147479) (lf 801722100888010764) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1080943082922508304) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 113261912113206) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869901) (lf 122606955347980) (lf 6241869901) (lf 6241869901)) (node (lf 16980599021) (lf 8707610881700160389140) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164980977407000588) (lf 1134986279256752144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 56630687883271) (lf 918833285130780716) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986815079) (lf 1004411580903374904) (lf 7986815079) (lf 7986815079)) (node (lf 3178765) (lf 7969822195638356869162) (lf 3178765) (lf 3178765))) (node (node (lf 819750800901554310) (lf 105558753935384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738507) (lf 8855355988668131672116) (lf 14832738507) (lf 14832738507)) (node (lf 7584211023) (lf 7748299118475156291592) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 972886378143219782) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1062964968028962898) (lf 1204357)) (node (lf 3020251149) (lf 963883575726948376) (lf 3020251149) (lf 3020251149)) (node (lf 647241) (lf 1116992771199762486) (lf 647241) (lf 647241)) (node (lf 17248952557) (lf 7305712368694143107080) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573461) (lf 981870486714220572) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 981897974504915022) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077785) (lf 945849385739436044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98966516703378) (lf 131951059927056) (lf 98966516703378) (lf 98966516703378)) (node (lf 16980074653) (lf 119859653066816) (lf 16980074653) (lf 16980074653)) (node (lf 138553297944780) (lf 972882532805312532) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056439) (lf 891794097059708948) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 12885426200) (lf 1269911) (lf 1269911)) (node (lf 57730333745223) (lf 927851479636181036) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 972888583004946506) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 7969822200036403380274) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 12953444497) (lf 1117024657037197336) (lf 12953444497) (lf 12953444497)) (node (lf 63227757764691) (lf 9150503900445091135552) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 7748524298456525225992) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 13422362691) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 13825065004) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 1135043453861691476) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521802424) (lf 1062950674377408524) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 31337759285257) (lf 810727103401459728) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 131955086458956) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 945860936248999974) (lf 942183) (lf 942183)) (node (lf 1056889) (lf 8707854076080038838292) (lf 1056889) (lf 1056889))) (node (node (lf 4362346521) (lf 5637505048) (lf 4362346521) (lf 4362346521)) (node (lf 58829174300683) (lf 1135020364117164076) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722712109) (lf 1062972122102333528) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 7453376419664914595896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357227335731) (lf 138548935098396) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 133055538421906) (lf 9150666030031676768320) (lf 133055538421906) (lf 133055538421906)) (node (lf 139104933028069) (lf 9002956938666584981512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 702640708586242064) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 1004418174752014344) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 1098993765584617484) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 918813494458548240) (lf 14698111123) (lf 14698111123)) (node (lf 13758963845) (lf 131956025983066) (lf 13758963845) (lf 13758963845)) (node (lf 1876069) (lf 122606955855914) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907))) (node (node (lf 160535408967684) (lf 1080962874132037656) (lf 160535408967684) (lf 160535408967684)) (node (lf 1053962173263995018) (lf 9298140893534214635566) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104396091621) (lf 945830694041518088) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473719) (lf 972878681561825336) (lf 3473719) (lf 3473719)))) (node (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 8855301932278463594524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 9298239987019668127816) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 945837291111350284) (lf 16712130803) (lf 16712130803))) (node (node (lf 46730922074131) (lf 6641530507245635469328) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957909034) (lf 136351656640566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398294557) (lf 122608834625548) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050861) (lf 765693307493105684) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805813397) (lf 9298140877041540218896) (lf 10805813397) (lf 10805813397)) (node (lf 98531217821732469624815622) (lf 1135006070465789996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1004421476508172344) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 9002839863767970807850) (lf 3293453) (lf 3293453))) (node (node (lf 8486322024707295297670) (lf 1116998268757737496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137707210) (lf 963869282075836468) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194347) (lf 8707529810309797806088) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 1062958370959196230) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 8707854113463434182744) (lf 1335431)) (node (lf 1433647) (lf 1135020364117164056) (lf 1433647) (lf 1433647)) (node (lf 7583948817) (lf 8855301948771138011194) (lf 7583948817) (lf 7583948817)) (node (lf 7852679251) (lf 8117369107938839773192) (lf 7852679251) (lf 7852679251))) (node (node (lf 42334217805837) (lf 1335320) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154581) (lf 8043744272225569259548) (lf 16443154581) (lf 16443154581)) (node (lf 5973401673) (lf 8855401038958056620110) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 1098971775351734284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 864770297587662864) (lf 1237015) (lf 1237015)) (node (lf 16980025501) (lf 112163608428616) (lf 16980025501) (lf 16980025501)) (node (lf 138553297830044) (lf 1062972117538930708) (lf 138553297830044) (lf 138553297830044)) (node (lf 2023663) (lf 8707773011286746021908) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 688152) (lf 1237135) (lf 1237135)) (node (lf 5973286921) (lf 1080973869248479276) (lf 5973286921) (lf 5973286921)) (node (lf 7181262891) (lf 1062972121162809418) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 9002839868166017318962) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 12886327440) (lf 98966515908636) (lf 12886327440) (lf 12886327440)) (node (lf 63228026183699) (lf 8855365002464456196160) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528306159701) (lf 8707754990291166740488) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706443) (lf 14362632278) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 16107044908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776150) (lf 122608834625599) (lf 16644776150) (lf 16644776150)) (node (lf 8389615707) (lf 108858631045132) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054144109948558278664) (lf 9297978747454954586128) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1441187619047669792) (lf 119860592590926) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13060808272824844976194) (lf 990896932522786854) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056833) (lf 9003074038853966594068) (lf 1056833) (lf 1056833))) (node (node (lf 532513) (lf 136347495268376) (lf 532513) (lf 532513)) (node (lf 99740291233317385788735498) (lf 136347495596076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 1062972122370768988) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 891813888269008952) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617462112403) (lf 85767544471580) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369429) (lf 918844280784126024) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 9002983960264349253640) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 819734300642705424) (lf 5570453523) (lf 5570453523)) (node (lf 11511308769138242387992) (lf 117659824472116) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 138003407855771) (lf 1004423672310235144) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 1098997064119549964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 7896134284241535614992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13691846788) (lf 138554572243056) (lf 13691846788) (lf 13691846788)) (node (lf 7852630117) (lf 1004413779524010034) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8117540261217354580006) (lf 3318163) (lf 3318163))) (node (node (lf 56628003266567) (lf 100061195714584) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315497035) (lf 8855256909476329340980) (lf 7315497035) (lf 7315497035)) (node (lf 9298240007368016167116) (lf 1062924286097981448) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391803) (lf 8707854095871248138296) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 3557187605) (lf 8043681221830785957916) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 9150512914241415659596) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1062930883167813644) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 8855139796094808195088) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824091) (lf 113262180548666) (lf 12550824091) (lf 12550824091)) (node (lf 6241820749) (lf 122610042732556) (lf 6241820749) (lf 6241820749)) (node (lf 16980484317) (lf 7969795161945964691476) (lf 16980484317) (lf 16980484317))) (node (node (lf 270363) (lf 864776894657298456) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 864793387331960876) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1062954527768805432) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 945849387216158762) (lf 3277077) (lf 3277077))) (node (node (lf 32438747488267) (lf 963880277192015896) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302181903) (lf 9298140896832749518900) (lf 5302181903) (lf 5302181903)) (node (lf 16040943823) (lf 8707610875103090622472) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 972888577166475338) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 8117540285406610391122) (lf 548869)) (node (lf 129205167055019) (lf 112155823800344) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 9150449851752004452406) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 7453250292487068925960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 945847186716147724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83417800140907063963435012) (lf 105562780467216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 860278798225293332) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 7453313349478921994260) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 1116978477548142616) (lf 516111) (lf 516111)) (node (lf 963883583378350214) (lf 105558753935404) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 108807751488355205487820872) (lf 972886383981690950) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424537) (lf 9002983978956046925866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1062970465587101788) (lf 1089541)) (node (lf 11745452175) (lf 981902372551442456) (lf 11745452175) (lf 11745452175)) (node (lf 925769) (lf 1116994970223018042) (lf 925769) (lf 925769)) (node (lf 16846332147) (lf 7748461248061741924360) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017453136196747268) (lf 548908) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407757334) (lf 11677319212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 981902372551442516) (lf 5973385289) (lf 5973385289)) (node (lf 141303956283609) (lf 1062947375842476044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 963849490866208784) (lf 12282159251) (lf 12282159251)) (node (lf 138550948823196) (lf 131954818023496) (lf 138550948823196) (lf 138550948823196)) (node (lf 1056861) (lf 1004400584578973734) (lf 1056861) (lf 1056861)) (node (lf 9445859000902036996286) (lf 8707809040083765051412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 16912449560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502125705) (lf 963882476215304236) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 122609640210514) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 972875383026942002) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79187223900077411688054791) (lf 3260771) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 16107700368) (lf 112160655638556) (lf 16107700368) (lf 16107700368)) (node (lf 102158438020456222074355730) (lf 1080969471202066496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 909801898499457032) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 98960543219756) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 860268901815189512) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 990902974870536204) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 9150449830861283524624) (lf 6107144219) (lf 6107144219)) (node (lf 2105537) (lf 14630469716) (lf 2105537) (lf 2105537)) (node (lf 1925351) (lf 1098983323579875366) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 9002812839971183280166) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368227) (lf 864790088797028376) (lf 1368227) (lf 1368227)) (node (lf 120410282221707) (lf 1135043453861691436) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016382146554406048989228) (lf 666607512983797768) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162419) (lf 909828286778523704) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133603213631667) (lf 8855247889082935050268) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 8855365006862502707272) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135043461982748852) (lf 1098953083654569992) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013723795) (lf 79170474541072) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 105565330604086) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956382669815962) (lf 122605478772748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824900700) (lf 134148204068876) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10477894764999764770828) (lf 981863889644453904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47833655336967) (lf 837768490630152236) (lf 47833655336967) (lf 47833655336967)) (node (lf 2007269) (lf 1062972119552196658) (lf 2007269) (lf 2007269)) (node (lf 3211529) (lf 6789203553321033809962) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 1080966172666970136) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241755149) (lf 7600959377255090946100) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063399366860) (lf 6789068426640514777096) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3408193) (lf 8707773038774536716358) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162451) (lf 990907373722501202) (lf 9518817189505810874372)) (node (lf 1053937981793255562) (lf 1117004865827602456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 647245) (lf 927841584434233398) (lf 647245) (lf 647245)) (node (lf 8657969257) (lf 8707628889501600137224) (lf 8657969257) (lf 8657969257))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025331) (lf 8043708243428550230044) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 9150666036628746534988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 1098969576328445964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99516339626117) (lf 9664364560) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980123835) (lf 113262583201856) (lf 16980123835) (lf 16980123835)) (node (lf 121510733389981) (lf 1004411578487455764) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 828743702276407316) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 12080021528) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 1116998268757737516) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044872) (lf 1062972120894373958) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391773) (lf 1098971775352242218) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 1080983764853276696) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716463577138528272) (lf 8855337980866691924032) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 12483584058) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 12885426220) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1117012562409111636) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284696) (lf 972878680487821324) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429905047) (lf 6715425569931664982032) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 13690896460) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1004411579695415334) (lf 876645) (lf 876645)) (node (lf 1056893) (lf 8707836061681529323540) (lf 1056893) (lf 1056893))) (node (node (lf 4362346525) (lf 109955994976280) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 113255335444524) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 1004423677678944344) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 1062947375842918450) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 63225610018867) (lf 119857237147676) (lf 63225610018867) (lf 63225610018867)) (node (lf 133055538446547) (lf 8855401031261475225664) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028083) (lf 8117513223126915891208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 927851485340483656) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765561280206010400794) (lf 860288693024784392) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846315707) (lf 990907372917112844) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 8043681215233716191248) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 972882534281707562) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 7969822193439333613606) (lf 3187075) (lf 3187075))) (node (node (lf 160532187676676) (lf 98961684070424) (lf 160532187676676) (lf 160532187676676)) (node (lf 1053962173398221003) (lf 9150449847353957941294) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104396091627) (lf 828737101985054728) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 8117513249515194957880) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061901273753084066) (lf 864776895999770652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12544308438262711230484) (lf 1080973869248577608) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8121147447) (lf 828743699054886924) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1116971880478343184) (lf 14161436819) (lf 14161436819)) (node (lf 136352328261812) (lf 12214501430) (lf 136352328261812) (lf 136352328261812)) (node (lf 8389369947) (lf 122607492284428) (lf 8389369947) (lf 8389369947)) (node (lf 16980599005) (lf 9002758786880050085908) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164982626875768844) (lf 9150548910053085855760) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217821735768226848834) (lf 98961684070444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1004413779926663224) (lf 7047274567) (lf 7047274567)) (node (lf 3195149) (lf 8117396148228301717546) (lf 3195149) (lf 3195149))) (node (node (lf 1035927981531652258) (lf 963875879145439256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906480331) (lf 927840484922605620) (lf 15906480331) (lf 15906480331)) (node (lf 7584210991) (lf 7969660047360073564168) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 8707836089169320017990) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 1098993765584797778) (lf 1335429)) (node (lf 7315234859) (lf 981897974504865816) (lf 7315234859) (lf 7315234859)) (node (lf 5302198289) (lf 9150666024534118629430) (lf 5302198289) (lf 5302198289)) (node (lf 140753663541484) (lf 7453286321284087955464) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622741) (lf 1080949679992766492) (lf 12416622741) (lf 12416622741)) (node (lf 48934106603593) (lf 1080977167783460942) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077753) (lf 972870983906312204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 98966046916740) (lf 136349106503696) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953493661) (lf 131954281152576) (lf 12953493661) (lf 12953493661)) (node (lf 121510666272924) (lf 1004421474092253204) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056431) (lf 8707754996888236507156) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 13422362648) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 109956800512044) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742763) (lf 1004421477716131914) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 8117396152626348228658) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 16174817455) (lf 1135039055815114776) (lf 16174817455) (lf 16174817455)) (node (lf 63227623530515) (lf 927847081992372288) (lf 63227623530515) (lf 63227623530515)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 13691543628) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 688172) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043081) (lf 9150566962934502342742) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 1098979471933243404) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48929945329673) (lf 8855247882485865283600) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 136353133035596) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 1004418176765280294) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 9003001981259928535060) (lf 8658034753) (lf 8658034753))) (node (node (lf 270361) (lf 117653515894808) (lf 270361) (lf 270361)) (node (lf 99739700883462732043010058) (lf 117653516222508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792478765) (lf 1098997069152944216) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326247) (lf 7748524324844804292664) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158069854226) (lf 810733698323677212) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089990970954113170) (lf 9298239982621621616704) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104933028021) (lf 8117540244724680163336) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1812111379) (lf 9663873040) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 112162266251316) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 972882532000006152) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 990910671452045324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 7896125277042280857616) (lf 12550627467) (lf 12550627467)) (node (lf 15369576581) (lf 136354072559706) (lf 15369576581) (lf 15369576581)) (node (lf 7315726437) (lf 1062972119015325738) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 9002839861568947552294) (lf 3252619) (lf 3252619))) (node (node (lf 1315106070263595012) (lf 1116991671687872536) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1053962173398212746) (lf 6863008549512073887796) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057823949) (lf 972852292208394248) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506487) (lf 8707836081472738623544) (lf 3506487) (lf 3506487)))) (node (node (node (lf 109960357789828) (lf 3375481) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 9150449837458353291292) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 927853679062138956) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 972858889278226444) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 7600761199080276983824) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 138550679928886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605901) (lf 122609103093772) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050845) (lf 8707628896098669903892) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832378013) (lf 9298239956233342550032) (lf 14832378013) (lf 14832378013)) (node (lf 118211393167559) (lf 864791188308672556) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 1004423675531460664) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 8117459198623085019178) (lf 3326221) (lf 3326221))) (node (node (lf 1400875) (lf 1135012667535654936) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 981883680853753908) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 9002677715489687502856) (lf 16175194343) (lf 16175194343)) (node (lf 3260743) (lf 1098987168515031110) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 9003002018643323879512) (lf 1204363)) (node (lf 11142328850567594852390) (lf 119852807913496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 630857) (lf 9150449853951027707962) (lf 630857) (lf 630857)) (node (lf 7852679219) (lf 8707664918298619166728) (lf 7852679219) (lf 7852679219))) (node (node (lf 80999653353768227677749252) (lf 117658683621400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476296319124) (lf 8855419025868775440412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901719) (lf 8855419053356566134862) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 828760191729549324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691192343) (lf 900799095143497744) (lf 3691192343) (lf 3691192343)) (node (lf 105565599989916) (lf 113263120072776) (lf 105565599989916) (lf 105565599989916)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 9002920916466635718676) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 14362001432) (lf 1564823) (lf 1564823)) (node (lf 7047028745) (lf 1117002666804314156) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1099000918181838922) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 8707755013380910923826) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 16107700398) (lf 100066027552796) (lf 16107700398) (lf 16107700398)) (node (lf 102158438020456222141603906) (lf 9150512907644345892928) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 9002902895471056437256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 14631067738) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 16643981356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 122609103093823) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 1062958370958917644) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210772) (lf 7600896307069098344464) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 131955220676686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 6789167522324991524902) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813393) (lf 138546786959384) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 138546787287084) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 1099000919389798492) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 8707755016679445807160) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852209159) (lf 3342701) (lf 40133852209159) (lf 40133852209159)) (node (lf 133602945179827) (lf 981870486713892892) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 8855355999663247949896) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513076) (lf 990866691792273416) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10134659219) (lf 864770297587499024) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 119858847760436) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675210) (lf 122604674154504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 120953259130892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 8043708236831480463376) (lf 1286173) (lf 1286173)) (node (lf 125358017413252) (lf 138555109113976) (lf 125358017413252) (lf 125358017413252)) (node (lf 893029) (lf 972882534818578482) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 8707836071577133973542) (lf 3326211) (lf 3326211))) (node (node (lf 56628540137479) (lf 963870381587218456) (lf 56628540137479) (lf 56628540137479)) (node (lf 5167996941) (lf 9150404814656219037748) (lf 5167996941) (lf 5167996941)) (node (lf 1135039063399416036) (lf 1098953083653816328) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 9003002001051137835064) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (node (lf 7852171315) (lf 8855337961075482624028) (lf 7852171315) (lf 7852171315)) (node (lf 135804250415315) (lf 981896874993287244) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 1098959680723648524) (lf 16577880247) (lf 16577880247))) (node (node (lf 29138736029701) (lf 9664036880) (lf 29138736029701) (lf 29138736029701)) (node (lf 16845856947) (lf 12482936890) (lf 16845856947) (lf 16845856947)) (node (lf 8389369941) (lf 122610311200780) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 801722104512135188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270359) (lf 927827290380009496) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 102260219002924) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108016365720617126) (lf 1062972119954849848) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293461) (lf 8707809052178392956970) (lf 3293461) (lf 3293461))) (node (node (lf 58827831894059) (lf 1080973869248479256) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556239) (lf 7527136373262611120182) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 8707836091368343273546) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 972892975212986450) (lf 90119)) (node (lf 129204361715851) (lf 963882476215304216) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998050958) (lf 9298023804341949300790) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 7748398197666958622728) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 7852171285) (lf 8043699236229295472668) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002144061571270) (lf 9150548943038434689100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 972868784883023884) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 109960827043856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 138550948364346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 1004393986301149204) (lf 68725718556749) (lf 68725718556749)) (node (lf 14093889000144529899582) (lf 7748461254658811691028) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10551816850932691550222) (lf 1134992876326060056) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1035941177416278150) (lf 963875879145439276) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13282196226605860044900) (lf 1004421477447696454) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490073) (lf 990885383489945642) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3359067) (lf 1098999263142936668) (lf 872488965)) (node (lf 16040452267) (lf 1080981565829988376) (lf 16040452267) (lf 16040452267)) (node (lf 598033) (lf 7527172407557188288576) (lf 598033) (lf 598033)) (node (lf 16443662547) (lf 7969822176946659196936) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017453136398098436) (lf 11678277678) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101717107957927) (lf 12080021548) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 1080981565829988436) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283577) (lf 1098976173398310924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1080943082922672144) (lf 14429642899) (lf 14429642899)) (node (lf 138551351476380) (lf 136352864600136) (lf 138551351476380) (lf 138551351476380)) (node (lf 761889) (lf 860288695038050342) (lf 761889) (lf 761889)) (node (lf 2105473) (lf 9002956945263654748180) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 98959536521240) (lf 1318945) (lf 1318945)) (node (lf 14564270217) (lf 1080976068271767596) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 1062972121699680338) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8707836078174203740210) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 113260167282716) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1116998268757901376) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 8707773004689676255240) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973577) (lf 112155286855724) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 11677630510) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978131) (lf 1004384089891045384) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599003) (lf 111057654333452) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 9298023783451228373008) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 16107044948) (lf 12953526433) (lf 12953526433)) (node (lf 1990887) (lf 1099000915765919782) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 7305739406784581795878) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400995) (lf 900818886352863256) (lf 1400995) (lf 1400995)) (node (lf 129206375243915) (lf 6715425586424339398702) (lf 129206375243915) (lf 129206375243915)) (node (lf 110016824881924623630434348) (lf 747672307484426248) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195187) (lf 8707773031077955321912) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205143287027277830) (lf 3539313) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 133602945163411) (lf 7084369465202851627036) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610133) (lf 9150512912042392404040) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 963849490866044944) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780468) (lf 109963377180726) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810525) (lf 105014500835340) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1099008059235991564) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875818004) (lf 1080943082922999824) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687948871) (lf 864790088797028396) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1098983324385181746) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 8707664936990316838954) (lf 3293449) (lf 3293449))) (node (node (lf 127005338427527) (lf 1116994970222805016) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315496973) (lf 8855337974269622157364) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 9002920943954426413126) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 8707854110164899299410) (lf 1106053)) (node (lf 1053944578863022218) (lf 1135019264605519896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948877) (lf 8043708257722201391158) (lf 7583948877) (lf 7583948877)) (node (lf 13577380161132323242088) (lf 9002776794681489833992) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 909820593553129611) (lf 3383707) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12148170901) (lf 8855364982673246896156) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 9298239989218691383372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 828755793682972684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 810733704834072708) (lf 117657408552976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550840477) (lf 12885590080) (lf 12550840477) (lf 12550840477)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 8707691946493453205524) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 12214255640) (lf 1564833) (lf 1564833)) (node (lf 7047028807) (lf 1135012667535654956) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860028488) (lf 1099000917913403462) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440925) (lf 9003074050948594499626) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 131403384971407) (lf 1117012562409111576) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 7600977398250670227520) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 9002839845076273135624) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 12886237248) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 13422362668) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 1135026961187029076) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284664) (lf 990893079265738764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 7379508356586416799760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 117661435084876) (lf 516143) (lf 516143)) (node (lf 942181) (lf 909832139229970470) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 9002983966861419020308) (lf 8658067521) (lf 8658067521))) (node (node (lf 270365) (lf 112155286667288) (lf 270365) (lf 270365)) (node (lf 58829174317131) (lf 1080977167783411756) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234301610) (lf 122610042863704) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 1098976173398753330) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 32439150206995) (lf 131951865233436) (lf 32439150206995) (lf 32439150206995)) (node (lf 119861130453138) (lf 9298122889031309770816) (lf 119861130453138) (lf 119861130453138)) (node (lf 136905641320629) (lf 945830695518486536) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805715081) (lf 1080973872671359048) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 102266661453876) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388745191374874) (lf 1004411577682149384) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 115455700910092) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 8855337954478412857360) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1004421475568648234) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 8117396146029278461990) (lf 3195139) (lf 3195139))) (node (node (lf 160535408967724) (lf 963869282075574296) (lf 160535408967724) (lf 160535408967724)) (node (lf 981897982156300426) (lf 9298023799943902789678) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057873101) (lf 891787497707765768) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359031) (lf 945857083797553208) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929043885775664726162) (lf 7896071240443822080028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1117002666804412488) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 891794094777597964) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1134986279256260624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 105015708942348) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719085) (lf 6789167512429386874900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361557) (lf 9298122862643030704144) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 981883680853491756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 1004418177973239864) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 828755796904312874) (lf 3244301) (lf 3244301))) (node (node (lf 1035923583015338118) (lf 981890277923356696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629963) (lf 8043708256622689763380) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449927727) (lf 8117233999950018412552) (lf 7449927727) (lf 7449927727)) (node (lf 3162439) (lf 9002983994349209714758) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 9003074072938827055186) (lf 1138823)) (node (lf 59926403964941) (lf 1080977167783411736) (lf 59926403964941) (lf 59926403964941)) (node (lf 925775) (lf 7600923351756606799930) (lf 925775) (lf 925775)) (node (lf 1990771) (lf 7748434226463977652232) (lf 1990771) (lf 1990771))) (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443187381) (lf 1116978477548601372) (lf 16443187381) (lf 16443187381)) (node (lf 66526426882133) (lf 1117005965339295822) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 990885382684229644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 810733704834072708) (lf 138548129792016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980123829) (lf 136352327729216) (lf 16980123829) (lf 16980123829)) (node (lf 138553297944732) (lf 1004423673115541524) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 9002902902068126203924) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 13690830872) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 963880277192015916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 1004423676739420234) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 828760194950823986) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 16174669969) (lf 10469343260) (lf 16174669969) (lf 16174669969)) (node (lf 63228026216531) (lf 7896134310629814681664) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 8117459179931387346952) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 13825761358) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418967) (lf 14362001452) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 9298140915524447191126) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410180837560) (lf 972886377069330444) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48932092846101) (lf 7084369458605781860368) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564847) (lf 138552156323916) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 972882534013272102) (lf 942187) (lf 942187)) (node (lf 1056881) (lf 1062930883168501780) (lf 1056881) (lf 1056881))) (node (node (lf 4362346513) (lf 119852807585816) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 119852807913516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662957) (lf 1099000919121363032) (lf 62129722662957) (lf 62129722662957)) (node (lf 3162411) (lf 7969885253729721565240) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357093109778) (lf 864776894657429532) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51133264076883) (lf 9298276011418640646208) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641205941) (lf 972852293282758664) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 79167790186512) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 113261777895476) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139083) (lf 1004421473286946824) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 118754235842572) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 8855355968876922372112) (lf 14698111115) (lf 14698111115)) (node (lf 15369609349) (lf 138553095848026) (lf 15369609349) (lf 15369609349)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 8707755006783841157158) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 864791188308672536) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7084369478396991160372) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 990866690986311688) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277113) (lf 9002983986652628320312) (lf 3277113) (lf 3277113)))) (node (node (node (lf 109960827576454) (lf 3424633) (lf 109960827576454) (lf 109960827576454)) (node (lf 3825639475) (lf 9298023790048298139676) (lf 3825639475) (lf 3825639475)) (node (lf 12618104419557713788950) (lf 7896134317226884448332) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130775) (lf 990873288056143884) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801122323) (lf 702640712344371216) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 105565599039546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398229021) (lf 122609640030220) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549869) (lf 9002776801278559600660) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345237) (lf 10469212184) (lf 14832345237) (lf 14832345237)) (node (lf 127007486189767) (lf 100061195714604) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 105015709335608) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 8707755008982864412714) (lf 3457297) (lf 3457297))) (node (node (lf 32438747504683) (lf 927851479636181016) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1080962874132299828) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 7748380183268449107976) (lf 16175194319) (lf 16175194319)) (node (lf 3293511) (lf 9003074066341757288518) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1062968266563846232) (lf 1335435)) (node (lf 11142328850567594852366) (lf 131948912214040) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925773) (lf 927843783457488954) (lf 925773) (lf 925773)) (node (lf 8255332435) (lf 9002812823478508863496) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000833945388945089052676) (lf 136350381572120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 9150566931048665137180) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 9298140911126400680014) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 891810587452260364) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838675991) (lf 918813493921415184) (lf 5838675991) (lf 5838675991)) (node (lf 138551351525556) (lf 13422461000) (lf 138551351525556) (lf 138551351525556)) (node (lf 1827031) (lf 860280998456541222) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 7969939277134040809492) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 14630469656) (lf 1826967) (lf 1826967)) (node (lf 57730333745161) (lf 1135017065582231596) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846266603) (lf 972892981051457618) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 9002902918560800620594) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 16107552912) (lf 102265050841116) (lf 16107552912) (lf 16107552912)) (node (lf 102157552558725185994768402) (lf 9298086860234290741312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 7748542312855034740744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 16912449580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 122610311200831) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255266907) (lf 1098987168514752524) (lf 8255266907) (lf 8255266907))) (node (node (lf 84628054252200188107210760) (lf 7600923328666862616592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441222253865320480) (lf 136353267253326) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925349) (lf 105014501376038) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 7305676356389798494246) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329821) (lf 864786790262095896) (lf 12953329821) (lf 12953329821)) (node (lf 129206509478091) (lf 1117010363385823276) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792233005) (lf 129757338239080) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408175) (lf 9002902921859335503928) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213615283) (lf 1134992876326191132) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995624981) (lf 9298077857433082495048) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863540) (lf 8707854069482969071624) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10403094675) (lf 900799095143333904) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (node (lf 8191345281055680184474) (lf 1062972116733624328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 1062970465587003404) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944730714125) (lf 8855364976076177129488) (lf 15944730714125) (lf 15944730714125)) (node (lf 15302459524) (lf 810743593928343596) (lf 15302459524) (lf 15302459524)) (node (lf 958565) (lf 1004421476105519154) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 1062940778773151782) (lf 3350935) (lf 3350935))) (node (node (lf 1324114368627269638) (lf 1080963973643681816) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 51132458688525) (lf 7896071253637961613364) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 6124985639985762959368) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3522875) (lf 1062950674377801784) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 9298059818845317169180) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 1080976068271833164) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 765703198936973324) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074117) (lf 98965710602256) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550758555) (lf 117660227125306) (lf 12550758555) (lf 12550758555)) (node (lf 6241820701) (lf 14966128652) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 8707664924895688933396) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 85767544340504) (lf 221207) (lf 221207)) (node (lf 127007083520135) (lf 900825483422728236) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642343) (lf 1098983324787834936) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 8117540263416377835562) (lf 3326229) (lf 3326229))) (node (node (lf 10994736874783114616842) (lf 1117002666804314136) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 131405532717255) (lf 7600923349557583544374) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 6567806576947399835656) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 9002983996548232970314) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p37615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12162428e270eaa3d3401d856f0aca1acc01587511f823f5c2a985430a8207443d1874d0f5e20fc0f090a9053e18748508f9304de09cc1888abd0c722afa3aac4851c4e00ac2a985631faa421c0e887a70eaa1dbc3a88fc10ff63dac0418ead07c214e23fdc4851c4e00ac2a985631faa421c0e887a70eaa21643b787a30e9a1fec3a88fc10b260d342b28fd70a8614fc1118ead041a01fc1f087b7210a02941dc85c91fa20d447e5c15d09861ade36b85188d671adc38586b28ea33f2c2428e270aca3f5c2a9853f0ac63f5485183d11d5a0fd410c81d10f4a1d44403839d07ce4222851c3d707d63f4475686dd0432182c84fc1d10b8e425e84c87a6a11f1cfc36386fc903b04f440e888f0f014226064904d8c1610b27e5c4851c4e3ab4013808d1ed6084c03d85530ac63f54408c1d10f4e1d543b787568f6f1b741f485c88eaf009c1f3853981920282242c5651fae150c2a0853d1ae21d5c00b801d00f6204429985370c3618747e58f930ac63f5484385391f8202347b58ead005e423c3d1874d0f5e1edc100908905de3d34139829f03c2010c7db83a30712121424182c08a731d5c2b18fd5210e15947eb88110c363f2c29c853700f600742a9854108a6130c1ed860b077241342e248119022158c7ea48118eae154c8438811069a164c84283a31f6e0f6c305856d0b8a425629d885510fe20fa842c59307b64212408d0871f823ab401788111e9a42243db874d0f46423a844c7571f8202347b58595210e01ec00b85430a7a07fc10d81ee90231d5c756802f011a3dac2ca9087002e00442a9853d0ade07443d1874d107e14ec1a58fb707460e1c1e0835a8eaf15947eb85530a8614fc84b909f0ac600d47ea802321463c2401890a121123d342b790950f461ea43a68757107e21b48538fd1102242a61a685930a7542262b28fd7212e150c01a802321424222408cfc107d62042850c61b0c3a3f2c0768f92a113428c78480310aca3f5c84b909f0aa6074c3d4875710da1e9c3aa88590ac63f5484483d7214e42847e850a78dba11a43255089a1463c2401885651fae425c84f855303a61e8c3a6883f0f521d5c01a85631faa42247b58595214e3f041a6853b0ada42ac7db50a78aa614fc408c81107a5422684b85430a7a4222851d0970a8615947eb909f006a008c06985631faa154c29f80e11f26187485387a30e9a1f1412b82ef21523dac10890a304463d32851c53f0aca3f5c84b909f0a8600d401180e11f26034c30e85530ac63f5485387a30e9a1f1412b82ef21523dac108821b01c63f2c851845d1fa220fc3d7834f0ade14ec0ef859300863f047db83eb21570e8c1ad50a98aca3f5c84b8543213e00d401180e11f26187406985530ac63f5485387a30e9a1f1412a829f01c63f2c41f834f0a7a165429d856f03e23d32853cead214b00bc10c81d4a1470d3c3d187a70f521d343aa8757101a216443684430c96130c36b86dd1fa205dc28c83d721430fac7568fc10432182c2c985c4a13f150c143827d1e123e4c01980e1004542762ca82170b89425e84b802f1d59426e17f81a4a13321cc42c5097a12e42562b28fd70aa6150c29f85631faa07440e9821504fa42547b55097803200e40268fb70ac63f543d1874d107e1edc3d7804b1e9a15b41a585651fae154c2a1854103c20a7c84b8f6b0b2a085429d861d1f2609cc177820100fa3ab284bc04d1f6e15b40258f4d0f461d343d7803903be086c2a1853f0419425610782f91f25424e42a85c4a0f71eac0e84811902211a42308fd109a63f2a408c81110da41ec32586dd1fa142463ab886d0c95423e2a981d0a11b1a0c09682bea117134c2295089844607ba842c5631faa421c7e985530a7a01ec1a6860b210a171482683b6a10f08647565085802e0fd41fb83871f6d420e23080d9021142062af828703a941fe341812d091541f60d781870a521e5c4478830a0f7130c2698fcb069e186c06c8442a0f3042483bc7a90ef7217c3bd50758ff621fc3b5487582c60fa405345cb8f0e20ec43d41198f9e223c43a41138d8e138203cc1190026044a03bc079001e01da002c3db0009171e2e5852d0b8d41ce836810ea0e316b404683d0a0df14c42c4506d81be03740d250658f8a21fc4345051a0ca1eba3adc56d0eb64162203c603080d321e0e48293190d0016002800320a11ed629084068ebf1d7c3da506b8f661fde41787f6a0d321fc3fd47ef8e9a1fba833c7ef20cb21fc425506390fe1eda830c29520b91d6e3fb858b0eb6214282fc7f10ff941761a082eca0b71d5c4085059800a000482bc56d06e141561f88360a0a7162c426c75110991fc63a887f0a0a3164c1db504f8ffe21cc40747b990021ee2826c7fb10fe21523d8c8810f61412e2b28360a093038408b48018eb62002823c87f0f5d41162b7858a8eef21943bb5043837a05e22f2c1270256008a2f0c5e50a7e1782820c129024a008a81fc6c7029e138281ec05703e140ee28e83bd080d06160c281810d7a0bdc3718c058fb2223c441466586520cfa32fc6650a82197a4f0c9e1180a0b5c16589d6980b278460282c913e5278616a82c705a6278281cc4a9094e124c5144c8781c218a41374a0d941a127c64350378296053c1e950358d3204e4506503388562522818c421129d40be0158031005e3712816c1bb0679) (ReplayFast.packedGroup 6 0xcd48774891872e43d2447c1c522051d960158764911b1ccc86d4875805a21d2443c55b214d1ede2ad87b6910b147489848818d8a428243fc1c5223121e688f910690e70ca486c48658432435241dc59b219920be10b90d690570d2c82b47ed8062420210fc32f043d0eee1a683ba86db0d2c1b6437386960dca152c32d054908861978220876f0d341db42f386560bca10ec32f04390cf6194833c86770ca419d4441869e11021b7c34b06dd0dc61a58370887b0d3c21e4445869e111221fc34f087d1e5e3f687968fd71fb43f547df8fda1f7a3c4c7ed0f11061e41d8186903720ec40d479390761e4a3f0c83b10551e1e41d8786801b1f8400647ad8fc21eb23bac7e10ee91da63f087688f9b1f843e64759905e1d62405c82f10151dce4178772902720bc409404590ca0112431c86510c51f0643287c0903321e440c482190f22082436c887110920a64438828902f221c40b47db910e1f6a421c88f10851d76447875c904f223c41347d9911e1f623e7c88f0f9d217e42f886c8faf217c3eb480990e620223ffc8730ffd1dbe439876e900f220440347a190fe1e823a5c87f0e95203643f880c8e0f225c383484991221c1a423c8950e0d2116449870690872234383453b908a14ea420c8430a7520fe420853a8f4320fc29d479f909214ea3cec8470a75061e3cf81868f371e740c347978f42061a3b0c79b030d1d763cb8186808b1d84022400d8eba00323acc75900191d4e3a9800c8e9f1d3c006474b8e9600328aac03706c10bc619582f085eb0cac17a42f786560bda1dac34d07690ee61a683b888870d3c2215149838e45228a0c51d228144e60dd91388227147408950fd838a43f2886c1c72219430e2bd90c2a1d31cec81641e78b3643a205ec0bd03cd432631990c8a14b157485250a9865642a23d7c34b0f5d40fe287903e84630cdc118440b8a42102a104c1c7041108360e3820c8417071c10544dd8a3a1372202c5210809100e29084028813148420442bd866a0af2160c33505810b0e19a82c2860f0ccc18341f1838a07c20f6c1c503d907ce0e281f2841f071c107426b839209aa137c1c904dd07ae0e281ea891f147c247448d8a3e1232245c51f09150aee19a82ba857f0cd415f4273839209ca136c1c904d909c60e482708423071c10844878a3e121a244c51f091140ee2fb903a89cb147427244e18a3a138226fc51d09bd138e28e84e297c7071c5f1507f8a3e41fa842c1c92109423619a908ca2a700dc825515182ee01e28a7c13d229b20d43c2c8790f0907be2bd81ee8f331e640c3514b89fa443a411c83b10451f4643c87d0a0cb419412a5149844a021410651478efa21ba8a2c5790d5d41562b19054a28717342e98550a283055c089513f80ae15ec1c5513d817a02e4011513ba16e448289cc73b0a5142f620f90bca2671cec25484ff01f6448485b9132a26f449430a513589fe443a899c1ad0286059a898c157016206920bec143225610c44138829111e221c3c5881f02ce05f423b512f8e66129c27f9121035e44b641e81670f2b1fb43ca510f8376443a895c1470d8244a621884cea24f00d41af44b78a3e12da892c5f50be61542891c83510ef21e443b5121835e13fc294511fa23e264c167898ea23f0b641688ae4989b3134622511d835a443a626cc4d0862314288dc04b006601ba88cc2230415445e38587130df9444e3199112a20f441c4d151158a3e19fc1bd848ca22703b422851118e7e428487c8550a21f1cec29490ab0cc944362d68550a217012c03747bb8fc21eea884c3eb06c1441e58b82cd15e544160718452a20743e487e5101803201ba87fc51f097543f602581f0a1f7147428f844ca1f315e42ba872497832efc2188bc0a1ef038c2284e4b9c96393422d8e549c97119422f8e4aa1431cfc85050f58ada00f42c5806521e721443b3c82f0ecd43c60198074a1df0b040948074a1db3afc1fb8eca97c716b4046820e97bb1ca431f86e093ab27541004bd78c0217f42a8420180fa08024f0c9e1027204d473649e19d5a04cc73a49d5a0c61daa4e0c9e1138227545eb82d917b9275616682d117c527064f089d513820b3c4e250eb8e261c2435a50e981060802873c0d900620a1c230908121cb41dc083477d905e1df2871c6f90cbd1dfe3f0877ea1c34384234845f1ca5438672684611cc1437e2a285470da940f62bd903ca1bb040c0b341e78e321c540f38230a1b7129c294433f8e5a0ca40dd833ea1b31cbc19e50d780fa1d5a86ac55d0b2a01f485281ff21a7418c3d150d1a16a1cf439250cf8a42147c1c550cd810607fa3e2c87f0f89432e05b80d0a19303b422a42a3865a0a8a863c493093e2812816c3292059431602880c1071507be0e28057045607ba861c2a720794306249849f1445099e011904104ce0afa85fc51f0bca008c0a481a4a17b10ac20b8950a1771f8c3dec88f0f7942e60c781a101a142de419878d910e1e3285ac6c521671b0c2a850b18b4a1812857c1c503dd40f60e2903ca15b051426844078a42030420350ab8fd220e641d8838a1531b040a382f4a1470ccc36890a18be61c92844c51d06661b4c39250858c6603b413748598c46154433a86608ff715640e947af8ae2010c1b9476583a21d5603187518f4a1d364408764890b3f4c2b18fd5090a158c31cd0871fa9)) (q (ReplayFast.packedGroup 6 0x49ae03f87569a472f1c14b8d229a4f01fc0524d239a4e04cc09b8cc9249234da609d27b006249ac5e38275066a4a343d187ab0f521f143be885f0212041c9458d231a8a0a5c6938137059a0b6469b8c130cae4a1a691d26b035a2f1c13a92710c96192439782d9067a349c3f382890fa2348c52f8254a50f4a1c91d8cc8a50f00c493d8bc704ea4a343d5877d020e04cc943528d80624a26944928b8ab234fa944cbc704ea074a943c2971a4d4a1634984670c914a0e3d4885f0c8d49ae9359281a48a347c1098ce6a48b49a4922527f8636295a93ec6270cb549c630e92711a4549ee06c80d71a66348c93cc333066a49de076863304e549d62d085daa4e700d41ae527186660cd430b861b04e603b469952638b2a498c68f45c3a132170a937c1cd24db4984050526b86622ab25bccb8d059a2de2934c333066e4662933c62904d9499603e80a4a4c70ccc19b85910b2608440468d2ea4c31dbc3d3525f8d520b9a92ec38d019201a292dc33306620c7a83bc10720ee1fea92cc5310b0d495e2b183f106b149561cb856d007a0dca929c565224d49460188107249f41dc0e9524d8c42036c220524b81c60452924c56524770e9c8934bd5806615941d3835e978f2f54691923b178d491e0ea923f8c9248f642f87a897ab0cd4198923d178f0cd419b923f178e0ccc5ea8b6303ee347c10585a3248b350410c8ce6a47f0cd419882e5247d490e37b831ea47f48fc1988d27248326341668ad0a47f48ec6918335066248f613b82e51a4d48ee199833504da47a43148d05050e351291cc335066e48de02581eaa44f128c913494f86561af442147cf8f9e1f8a4a5c94f0856105c4a5494f929e106463252358896123a316c6310c5948ce35e86e284c309840778627053948c6032875103a548be0ac86d309c1478e39691e2a45b02c40598022a4571a0416142a58ce2048c152522983ee466a0b4c50502d1489e08f866b08ed489620b89b0a44714145a55221a082008c12d82bea42f10942098a8e94fb105c53e4a5f85a2047433682a493ff27fc7ef8697205527fe34986991fc527ee90b8a21094a27fa24dc49b13f5297652e8bc309de297a52ec4ed0a0a2972610c6bd0d76308224dc4b10935487e2dd86e4a43b04b4247498789da261a638c1b5027d27ee90e8c71096627ea90ec49d093e27fa24dc4af093628a290dc66b0d3503ae2598a0c81cf03ac07381a4a433140428184eb154131be25884a918dd485e25784a713f14856280850309f62a62909c1b30e5e0b4c19e52118e5e1aec27a9192a41f0ccc0a681a4a41b053c1e184e292d3325c20c8968a41713f4254910ea38f08342fd91c6a413180c0608408a2e7052c05d9172a40f05cc8365205806e0452901d2010cc90bde17b92018fb61f928ffc5a3041945860dd9160a3fb1034210841d129547ee3148660a3db47b40a9826aa3f3158432e51f7807607828fac19b058547b684291ed04d947ce2d5820ea3e303e40d48166a3df1aec37147838fb61e0a8f6c63109c147ae09282baa3cb13f40da91e4a3d3038413551e7825a12328f2c4a923c714a488886e0830b07dc0c251e1878a055c27151dd877a47720b2d15b02c9477e0a981a4a3bb1c2438691db89c606543da51d98f2a05a28c3c1430d7a461c0b451798f0a1d82856c6bb215a45e437151d786561f643ae82f50236091c15f483f909a20fa8cfd19f0771470e39f91c2a3ab12a489c51d3a0da04528e8c03321b6008a8e7d0db00dd47368888528a39700d41ad51c98f0a1f9c19e51c78b5a1ed28e2c3790809470e2fb91c18bae18528dfd03d075146f629f854b0cc146ee4108834a37320a441951b78fc213428dac66502d246ce3c987e8829305240a58022a36306941598230a35f159433051ad814a17248d5c77510b946a633d87248c5b18b439251a78be2087a8d2c58b234721343d251a18c3a1e828cfc8010f39467638d8230a337050c35e82f6a333168c10551978aca0d7a8cac72f23271994371919190da1f928c7c1f705ed4636422882108f11db6426876ca3170cf48ac813ea313410416048978ce2048c23c466f8d7a050c19585050e5a06bc41888330fb21e3443682f705ea059c0b486e30dc2225c03e85950c3a035c04a85c510aa418c3e287a103fe095433785ef108509a6366815104d20c1a0bec0fb0ce205f28c3c6e30f2b1e544455185828e1b0417b51839d2a08647c15181809642ba8bfc56306b145f63978664a2f7065406851798fc222228bbc55d22eb086485290970b9145ce1e0808ea2e30ef4203418190c21ef43ec8181043d061635e86e3030a220c8b7c7bd043d45b60ac86d309c545ae1ba8404a2d303ec0b3482d86ea102438d848c8f1304ec3c4882ca2cf06b48b2c7390cc9458e2fc8614a2c31cec332515f880e08fa3e1c8390f8540ee05b903aa2bb050c0b448678fd6219a8adc78d0f0545663c387e88303060417b5157828a1aec894513186820c9a88fc5f10441446629486e3222321b4419510790da1b8a3ddc7bb0f3d440e08f813ca1eb210c41850ef810a02343da50db808e01240d250d9830e211a86bc5f7081143562fb8614a19b0dd424650a78e5a428628285288fbf1f7c41e508181da18cc1385057801e006408b48978dc2156c3714895838a44420bec4f302f9099e19a82669127) (q (ReplayFast.packedGroup 6 0x9c414f82a705f23d8c7c7856f007601f40f087b10e9d0176733805d03a54a0606c8025001e188413d81d30f461eac3d287ef101a1d9c426844108de0e249668ff6a1a7086455a4c6b843209d413d8e1f04e20bbc17c8c6b1c1d3f8613a828104de0a9c717443f87ce0ec61ce8c5a872b0f841db4091854e09ba02ec7ab0efa041c048805d163d02460488b2c86df150429f85530a7a00940098011001e0d3c1ca80d906de0ec48158ee51cca086477e90a519ce10fa77ec025002609d413d828125f63ebc7f082a704e23d8417c803b1f1a4a8c0e8443f81b20094008800f214a1eac3be810702663f8477e846f088210fc31084c31f5e0f4c144900307c22fa277ec38921a63fd21d8c0d90aa6009430d83b1203e3b5c10c828726061fb422187ab0f52130c3be885f2106192c443815d0dae146480c43b18a7e154c29e80250022003c1d88e631dc60a1c940861b01b20094008800f0882110c23784c307120f4c7f99001007a01fc97e43b18c36036429f85530a7a4bfc6ec828726024bf49818441088611bc261838907a63aec76383b11df94c0e1439280a603036401e8ebb071211bc2209281a502205297ec2870c3603641a7874b001a21a440a92fca5ff186c06c8219050e1fb43d187a9101a217c97ec4410c9211bc34384bc872b3cdc79c8df11cf23bcc1ca846f07123c4c869c3e71dfb0e4462d4ef3843209d413e8efd04e20bbc17c8ef318d716540e890d304010e5610c861b214a1e8c3d5880d0ee61104005875686df1244217836f071211bc83f92fd18d6398c1ca902aa5fb3b946ec8395826a0e52635c0d925fa04d46358e64a5fb03641ca92fb21cb439485252fb84ea09ec1378fae872b036430d8441102a1dfc143810686df0dbc75d8ff31fea38e410c813521cd0dbe06c847106de0e547318e651bb231ae30d82190882339c3f6436f88e212442178c5b18d627e409a8e631cca37641f0821906de1eac3f6436f88e2121c244871b03360dbc1e889f91e3204d4722436f90261fdc1fa840b06de0db41e980090a66130c222521d8d06487297cc29323f54bce97981d2a5ef1ec43d2524386660cc414b9242a5eb157c30e81d304aa4bce3e287a2a5e30a5c32f52ef852e1aa487151b5835a46d2927d24f02114bb606d8621088534ae6958846a5d7158433152e98b42178a43ec87d0fd60cf2973c73506794b960ae831ca5c7038c08852e18df24b6a96fc53f25bb152c32d52db8536197a96cc5950b894b5e37d85e2a5ab15042a585e2a5a71a5432452d184320742967c4c507714b361ce856d007a1624031841b06e14b2e84b85c4a59315b4305838f0b114b1e03190f30b114b1634c858aa5870fdc1db505f87520d7a82cc137020d00161fb800520be4162946c7ef1096162238cc719247242e494652c18ada162295fc76b20d20eda95ed05f076d4aee007835ea573189c22852b78536045295ac6270aa14ace16882d916e94ac62a285e2a55f21342c352ad8ac2196c2a585daa55714f42a285dea553047c90d85cb8b9604f2920d24115994a9e01e8064a46300c40999230a54b152c32e52a380fa3322950c00f253f006408a529d8dee198a94dc3330662490a94cc03d0266019294bc07d01411e7e3cf87ad03a14a561998337252716b40468210a523339c2205289805609f43fd524587b617128d2d1a30b1141de2ca87a0941b28340758a06a0b7003c1ae4d45866a0cc443c4d418b360eda619cc33181534fe3d181d2941b11bc24e8a0c98670b341688c329a77003c1b04d058aae09fc68247f5a0b61fd2699c559234a1fea4b6c96d093e23b2697c75103a134ae05781869a3f236c16788dc9a0b187494240918f461eac3a5877d01220422673c8130f5533263ac87aa991f0cd419b857b00ae07ca609c031050204cc83b4719982634146998d3b006e332438c83e31a822f1e2b183608e33304c6828cc9006e0d846098d051992454c69987190e461c442b18d3f0c2a350437e860b178e323a664ccc9005e339a664c3d706660cdc6a28d410ac60fb46738d2f251233242c8859b0416347a664d24500fe1e8c3d590690ee60edc05083f7019234ac66492638746449a922d2450426347a6a2d26319cd2f1e6998d3b182634145e386dd1a89498e9318d331a76304c6828bc704ea086485287a721321edc6a2528d866e0cc411d52818f5a074a6a2c29b1a8934ce6098d05006e41546a08d331826341401b90551a824a3469f860b24c645542a99281178e09d4947c5c510ba1eb40e7528da502304c6828bc704ea0f5c01b905507d635046978ce70aba498c01790a500fe4a2e3d187ab0f4e41a43b99099076e028420d85c4a36746cc0b3527b8d0e130269bc07f1a471eac3b980a49827348c6a28c130ac635049319281251a34fc3d390990abe182c2e28d3387ce339a609cc131a46351494687ab0ece119c69b80312476339c6648d3306b20e341d08d2b007a49c606480629a67304c6918d4508ce34dc91d8cc908d234ec673928d0f561dcc94092709a47304c93d8031178e09d46918d331a764a343d5877d09fe0412699c5651a654a1e23d925d809a0e22699cd33251a1eac3b987672502348c018923b24ba339a699cbc718261c4438f8d3708b634cc2b28627052e1be435a865aa4bb332492e835924e30fac1f88d2f1a82) (ReplayFast.packedGroup 6 0x942178e650d12116c8708e5b074238f441386d90f4641a496b85910b4616847078e4900fa0f74961482784264b5c2d18e0e8d1300d402e805b00221a2236dc7a303a11b662ac81d08d6f37f41538fe10a8e07c2344c6890b4616847078e4904260f745d146898d122e8c1f292d71cc11a2610992d70bc6383c730820f02c60f941898a8286cb16841e8405d806a0094008836500b90ff637a851286cb118430d80d9050e157c1b28e63214a1e8c3d587a9101a1df442f84432106221c32584c302ba1adc72e43658abe0a1c230861b01b20d941fe8e5f09a214663d187ab0f5220343be885f0886420c7e5864a89a30a1c3fd43fd850e118430d80d902c6420c3bc877b101a1ea422187ed098613141098e471c1a0ebe2d683d286cb157c14384610c36036485290e525fa1e8c3d587a90882110c834877d10be047c2619083250a221c325864902ba05840af86d70db61b6434a8689027e14643c08cd9104e210c3ae84d107fa0e5202ec05b06b200d40128e671cca08641f3805d1cb60e8471e83578aaa4b241aad1a303a1017622d8ba280b700d401b802500260044007853d0aa614fc2a085650ac60d5c1aa805d06ca11841d7805b1cce37746358219214a1e9c84c8e6b0a6e3bce1f3860b0b8939ae85287a5109a1e9c84c87a3101a086406c836f1c920f4c261844508de0e249648e3c80b7003c0088013004a0d9423083af00b63b9c23085530a7e39ac0e887a5109a14f477985331fc53bce73581d10f461fbc3d587670f4a21349668ebf071211bc3d39099101a036422284c307a60dbc7654e6b81b2085474d820f05de0be47798ea680b7003c0088013004a0d9423083af0a7e154c7358efd03a21eac3b38773073a03240348063000e016a77ec0d9004a00441098f8f041e0bbc17c8fb11de7188413d92f304ad016e07d805b013939ae0078011002600941b2845b08c20ebc06c85530a7a0d3c10c81d10f461e943f7884d1cd63bcc2b68397007a434c1b9874b0d0e11bc03f84bd1ffd3bce012821903a21e9c84c87ab1016003c1b78fe7070e0f9c1ce80c90c160fd42164e6b804a154c10c81d10f56202c064853f00220f441fa83e7073a41323ddc3f507290ebe06c85410a7e154c29e834f20563b9473282191dfa0eba3abc07f07c202821d7c00f214a1e8c406904701b20094008834f075e3d8401d874b00fa01fc7c6900307a6130c3ab821b03be14cc2b884451fea11bc1c44757802208321d7c00f215e086c11188651f190d962a0853f0aa60d9479b8f391be239e47798219214a1e8c3d587670ee649ac78c83d3098639e4406861b0a7a0eba29dc4c110221d0c39243af81921d5c003800b00c611141c8846f07123c4a1b2c34f075e37cc6fa8dc50432186c1b290a50f4e1e9484c884d0c16154c1f385c70b8a18f492c43af8a8214fc2a9853d075e14ec3dd85531cd53bfe289851b1dd7053c2724e6b843207443d587731cd6001c3ab4e6b843207443d58767073a49c2408c4c10cee12e23ddcf3b1e36186c3dd83d307a21e8c3d584c307ea1fbc406876726063c541c4846f088a0e74064800900c514ee1a7807f0a763cec30d87bb0f461f1440885310b363bd47358eff04fa036c12b874b05de00ec10882231dd539ae79d87bb0f4a21343d190471cd64a0414f82f904e539ae79d8e6b073a162a735ceeb0d2a3c3c15392a290231eec3d190690c3601fc1a787a10ada3c541c383f507ba0eda3ddd30725123bfa29dc07f043220421d8c7730ead0ebe2a98e7b1cfa11641d88e750f4a21341ce860b24f6163a1b7c5930c16491202ec53f0aa614f401280130022003c1a7836f00ba14ec1d78e7b1cfa186c1d887a30fde41a440687bb1ce2164c3d0856d1cde0e1c1c483f508de110400583db076d1eee1e983d109860fd421e930308de0e24737443f8ade00ec0ef43b18a82154c94481d10ff639ac10a82751ec639a21d7c5410a7e154c29e834f087e3cec30d83b11e2a0e5c01e8c5b075e1d8c3d18063012e07421d7c56d0fde1e8498183af07ea0f4478d43b18c360e2423792911dfe4c1c1d887a31e3620343dd83d2a523186c06d929125110ec61ee83b0a60f07443fd821304ea3bd47b1c2f904e10e5603f859307291eee261843c8a77150429f8553069e37cc6fa8dc50432186c1b290a50f461eac3d49063101a1dcc42f864b0c921b5c36e86951bde379429d8de325da130c1e985191bd2057403f83e1014914ee144827105de0be49808de086cb15042a9827504fa0a0c6f18de504de09c415382ef05f2377c6f0856f0b2a1eec980405d8a7e154c29e80250022003c02e8f630c3603641a7828706ca376c97e8441088611bc261838907a6373c6e8856d0b26131429d8dd710be1dec3259083260b1b5c0ae8518a5fb0a1c97e4365850e0d9497ec8150f5a1fea1b2d3050c360364220844308de130c1c483d31c76391c238807f1cb24bf41b283dd18b54c16143861b01b24bfc85287a30f561ea4406877d10be110c841864b250a221c261815d0dae146472a53038ada0e5c01e83709057110c3fa882aa603165410b8200a5f70a9c0f852a3851209ba940c56f23ed017602e8f631bb9434e2b683970b153f8e1ce860b0b113d8e1ce8b1e80bb03642a085530a7a0094009834f21a6399c6098fe325023ec402e827504de)))) (q (q (ReplayFast.packedGroup 6 0x3316071844e99871bec0bb851699030a1c0e94a7d8d0e43fa173c34105cd27e6679913f19d1261e28e8521130316841e6496d8a3a1bec2894841809a0e12372c72d0dc904fe335811f0e6a0b6419e87e70f0a208443b813f08f20e5c34e483b89da2a4a407c72f0d76464a3e6c4fd0c7a2234891869a8f37485c53e8a788ef7261c4c046b78e861ad2344c0e708a117160c4917a8a5f12cc4b644d18086077a1b5c07f07be4b3a0edc2190fd9061e1098e0c824309f41438de280bb14dc2214045806a0094217805d07ae061c268804521c20fc41f58e671c9208642ae80ad0db23992056c07f0b264a2a022c03509a2061c06c805d07ae00940098011008a185c3108e1f03b6048472483ed07d6399c730816310821f343b5827520c609c417782f90159076e10c82131cce383c2d18688824301fc2688035004a061c022852f0c2e14dc02e83d70026076c0b18e6107e2399c635812083b701fc1d584d1006a00940c380d9008a188470f86170a6e01741eb8013014a1dac3b8906320d21dec1dc8109098a09d4730827107e2076c1778e67015b4c047074045806a13440228e0f190239240c380d900ba0094009801106d6086473383f1015a39840b184c5101e04221b5c03509a201147078c811c9201fc0c380d900ba0f5c01281db1cc2058c26286b70149076e01a8e4900fe0f5c012801300220fc4733855d0b2602b4090d28b214902b613a827b1c3e0be4138854b041d011601a84d119023924670818701b201741a983d7004a004c007834f042620ec73083f11cce011413d85c51c3d01162ae859b042601fc06c834f214a1f3443287a302c2057c406874b0f42076c2208121015a0dac022879a907703640b184c524ca1ade221880d0ed517161408e2f07ae0fc473386b70aba166c109807f03b61dac42a80a50142171407c842913f1076e2cd90630e961e840ed883a990300d4268818701b201741eb802507da0fac7338e61043215740b187cd04f6387c42088878ee641ea420c16324ca383c409c2f917c51f3683c90a489a3061c06c805d06a600d401280110c3613441f683f1050e1f340b1881321061de43bd87c50f521fb41098e050b46083c17782f904ae38523e6c55f050e118430d80d90f9a205443884410c92221c08390e70ef2084c3e28840910f1a1c23784a3097a39523e6c2870c3603643e687ad0fda084c420ce0b0b46083c17782f904ae386a409c4610c3603640b184c52106203e221880d0ef11eee20c83b489a3061c02e8353006a00943dd8e630abe0a1c230861b01b213443d187a9101a217c2208649250a11bc34384bd1cb11eee0c384610c36036402e8353006a00942ad828704324bfc85290e50f461ea43d3880d10be426422088870c92128c72b8e5507d60dbc7204187806a00dc0c38df0887b48bc1ea4187806a00dc6fa861b0abe01741a983d70022003c1a781871be60fb41f88de91bde01fc262845d0f760ee43ff880f108210f42b3856d08de0e246f347bb8c3616442cd8de1041e0bbc17c8de304fa036c12b92ed06cf204c3e54187806a00dc6fa861b0abe01741a9834f0432061c6f3856d06ce37bc22e838f17290d9e01a803704320fac6f4859306cd061e01a80370432186c2af8353001e0d3c0c3845d1bde0fac6f4859306de0d9c42a856720d21eec1c34187806a00dc10c861b0abe0d4c1eb8025001e0d3c305818706ce164c6f483eb1bde146636e909e830f086430d855f0a62159c2b78ef30712377c42a885d08de20343d68441214a036c1418de32186379202ec05b006a00dc1ac805d1bea061c6f98df10a32379c1d08ded07ce182c3498459190231fc3cfc7430cd31ab42f7c71b0c29146601a8037030e00946f88df307fb08641ab4367a12a3bca0c3c035006e016c1ac836708ba37bc1fe81871bc10ff601b803508b237b41d08de71be215b430d855f004a0d3c109879f006a00dc22e8def00b6164496b4367806a00dc0128013001e14646f0821306ce2e8c01b803500b6178c37d83e51bdd0d9e03e82130b2215142a5859f0b4216746f4886f1bde1bec1b383fd17790d9e6f4861b0abe10bc26184e502b20d9c3d181d504ea3c4a1b3c34f20d220343d083bb087a0fd41b3846f0716379a1fecdef0b62186c2af8cc3069e2edc26583fd03aa1e8c3d490630f42217c0ff86490bde1ca4334910710910ff66638cc504ea09f41418de31bca09bc15583fd0e493c4e138827d1bc521be21784e710dd146601a803700b6004421785a30a3237a41e985a3030e48bc107468985f2083a28cc035006e016c1d5842f1dfa1bac0c384dd0a3237ba0c3c6fb1df9017602e81870d112fa636384dc90df137428cc4c507be31f20c3c4610c36036402d8035004a0a1c2af8519030e420c3bc877b0efa20343d4886f08861fb432582130dae178c2d185a11c16131470241878a32157c14384610c3616c406c805b06b200d40128011069e05840af816319b22fa477e8e0b042601f487387ed0f461ea4406874b10be110422181210c96192435d872909461b8c72a88890742061c01f8e369dfb168c2f14be982c6157c14386d70c9621c43d687ed0426026c7058be90b460c441074519804a1462735c5a30bbd146628c82870abe074a413c22323fd14662af828708c2186c06c85188d13017402d8359006a) (q (ReplayFast.packedGroup 6 0x4146dc8d791a3200dc14d835f022a0e340698cff1b323374013909f1b5e0e846c580c9007a018c3b1874b00fe01f465a509f820a427a6ccc0eb249236626bccd791b33148c6d7410581d633846d281050a3e147429086f90a2e144c0bb83eb1a3236646bc8daf08b604d466e8a351b1636fe23883f7192135e607581050a3e492425d8cdd0d5204cc6bc4d53961e0b34576470787f214943834cb59aa6366264bc0430ae20dc2075c0eb07ae33fc1ee83e71b32261c6df4a09a1f615041b040eb941232d46e08daf0e3a1c3c3568c971b32041407583eb213f148c6dc40eb8a3e03aa64bca351b16041428f852107ee325c2518c909b83147c1d384b8996b33fc5048dc10e2e068c387819119ba32d46cc8a0101a20fac1f680c91b7236fc37e86dd12d532d684f8cdd19fe28240d1819101a203241fb8d8b196a430c6dc87210e1e254c20b83f10c2a259a872c51f0a3a113c87d80190a8e433a861c4e7098a430c6d24cb58a3a32d41d084131299430e6dc8cff032206646f68d1902f2058c47b509f99ba33fc50481a30322148406880c912b128266e081050a3e147484f8d1901fe1184233846901e636946d78db921f6113c25c8a090a82004c1d083a71b7e442467f8d8b19ba36641a5803d00fe0fdc3a987ff8ffe0e5284fcdc10346147c0c88ded1b4a117422c8db91b5e12e41d083a719fe03446c58cdd0192256c1fb88ef1b31256e28f851d0a42256c218895c9aa7280c6a9507b807e1d2a3b0c8210ec132d6082870f0a3e1c7428e8daf0d5a12cc24f8cb4a09b047c0da849f0e5a3f9e8a785289fc301348674f638dba32ba51ac51f0a4228d2706c53d2561358e20b8caa946b01341d18384945703241fb895c942b06440cc851d01e2058c0bc84c508be2a4a507c3f11417158c8aa4a098a3e14742308da520aa281e009844e940b147454c84ef195d280e28e852113a302342d683d4939318a413848ef87d62802474c0c911ed0eb637c851685ef1b5c28b410593a236bc50381a30a3e064428e84b9020a369467f82f71b32280c6c583a501a2337406488e90862239217bca07020a36941d688ef05ee1c84387851d07de185450784311391280e50381051b4a0fdc1d6c51d0a4228542188a10820b33fc28e90fb0a96148428f844f003a0f546cc834d0a8e00648678d8b1bda34643138dc12226358c13f80d30a820bdc1d686d70a2e05744e88daf005a01fc08287790e9600f491d8cdc93a3280c51583ad140e2814501863709221c3c38e89d10d6a0b142188e0d068227aa502c51d09262872501c4910e1e1c7435689d09393105c51648ef875a1b5c17b851d0a250eb647783ad05ee281c28f851d0a2a144c5018a09140a10c46d290fb222637b43138d631a32370413f831b1391280e6df8a011b320f8467f4a018a3a14841e783cd002214fc1b049cb881a105c505497d9406107c50b48ef875a0bdc2738a070e421c3c29088ef1a3228042888615141e0fac6cc8a3512fa040c24989cb221e0c5c4f44a3587ee362c5038493082e104c6d783a113f9283e2908a11082e287a500c3ad0a42286c390870f082e185451a48ef940e14746f68da511de28c42188a2291df274417b851100f2195447749d1940e147c25d8daf20722742477cded1b4a1c3c28f871d1b820a546bc86af097636bc22c869714410eb628e852111de261c6cc8a011462286c1d68a0e94031bec17b49d1893a2882477c2f70df60bdc1f78d99140e068c0c8852114360fdc20c84131b1623bc50080d1074a43046d742f785ee36e428e84ed2099270e17c831e85ef36e428e82f71fce28c217bcdb905ee34647b18fe104f6358c4db8da508be266a4dbc51f0a3a43224bfc51f0a3a14841c183850a8a005c1ea42f79ec601e483d8d6319fe0c641898f6312fe0b146dc851d05ee09f46e086f7213e36fc10c84e9136d0bde28e89d1138627144d381470d821cec0dd821305ee0cf284fccff0dee36fc10c89b2a0f73d8c83cc0e124093ffe07081149ec725fc6dc8f6304ea1b5c14486f7052a358c6e08d1901ae1874234855f0062041c8a3864a9ec71c5c3878a2f852e1bf24bfcdb90e1e1c7428e897f0d5e3d8c7ff831b20f228bc2778984a0f335e4387871d12fe1abc6e0869721fe36ba7ffc97f0e2e1c3c7b186fd1b8235e46dc82830a3a14844e889cb09d627242eb841713a53d8e6dc8fff1b72147483c497f9b7214747b18fe120f625fc3bdc77b09de1414518497f8a3e147432a865121f612ec6d28daf08ae2874277897ea0f73d8c7f08db90a3a0c6c7ff90799462413627e8a1c9fff13b47f3c4e914453f866dc851d13a213a44e64f639af236e428e82751ec60a0413b8d191ac618a40708cff04e20be46a982131f9726dc27689bc9ec736e428e86f71b7e33fc10c89b709d226ca78dc0af234d289628f8521144a284a789c51f0a42324420c896292ab147c2908f1312aa10344ad4f138a3e148420c842118ed28ae6708da4940f147c2908a13136a281c512c417144d281e51585210a3e284c28e8a25140e3c4c1d68cff1b7e366410b90711aa528ae28f85211426147451287210e1e185420c85b10bae239c515823909da27b40dd880e9e27148428f8a130a3a28944c38a07075a3662706c1bb0e761aec276887323221b826f6c51f0a3a3312670c62721f5) (ReplayFast.packedGroup 6 0x1eac3d3877305ed2576019910102291726017828b075a37b46c880eb0aaa17244adc177129b0a5403c45c99b3a186c075870f0a3e1c7428e8d6d0d5e1a5414181d1178248fa17bd099014a17240ae82f690b71554668836f10aa216c8348773072a10643ab428b805e253466f8d9b051603ac2ac86db12b601fc1a6874b01a648124a6cd9b00660a2c94f803300ea37b46d3851f0a4228d41d38d8d1b6632d41fb847114250a2e03f834d1bda369c0758275129a0a2c6b2802f19fe036c3d187ab0e961dcc01c895b19be00cc03780c507ba02824adc51f0a4200f401d89559b1a44fc6a1494d853635f413a8ded1b4e03ac387871d1b861abc2ab861b0d2a33fc3d4885f0c92116487f8db291c30afc43c474f8fe201841fc82191bda369c075802f0a3a05dc1d68dc30c36145c36b80790aae09d414a8d7d0e9e1a5494143ad82ee14741d64005871e00123f8c3f90fe20182437c341052a0c9a3f8c51d19851d3e13a87fa8c77168c1074527955a11d60dd873b067a42ac89c44378b460be443f43f980c2343c21b83f888e70d04122443b8a3a1be42894439893a161221bc34d01d611cc390870f0a3e147429083dd07ee0e3c21c83f11a3618542aa85930c160e546328c9d19361ff4834880106a2213442a879d192a16142e08617086e18ec34386d721f6196c79344398a3e148463b8c590872331c1d38d15092631d221cc1a30322148402c80c901a225421fccd0f00c203ac0d181911a1a0fe451a8cc70872346c2b183f108760e8468a80d101920f74470849f12a910ee28f852120b60e1221cc5210a3e44fc6838a35198e00ec01390e51a2201fc1a684730aaa164c21c884b1fc510e63a5843b0f410fe6686807f069a03ac239851d146a43941fc8d110a2625b437c8d1b1a3a15542c983e10c36467a1fcccc701d61c840d1870f032214741f880d11a361854064860b12e101860c8819907f2018468b8d0f02f210e2239c51f0a4215bc2b68d07227e343221ccd1d01d61c3c38e84391a2a1ab43498463195a13bc54b44398872344426281a30322147423a85271a1a28d466380d1073a11ca293c51d0a420e3c1fb8c6288eb068c0c8851d0a420e841d38d0d198e0344515443980fe0d3428f851d21f6113c2a3854101a6006491d90cf198e343401383f7007a1d3c3f8930280c30fe40d181910a3a148463f8ded00c210e423a870707420e9c06885271b06334c1fb80c912b21afe274895c8a4f0fe463f8061087211d4383852708ba1afa383c51f09711afe0d1819107420e9c6c780d119c60fdc064895a8a4f0fe463f8061098a10e423a87170346064428e852110de324c1f985630a4b48ec068841912c911d66f6870f0e3a1ab429184748993334c51a8d8288eb14746db8da108ba369221ccc7f07f201846f68a7d087111ce064894c8873147c28e84391b6e36a422b8ca4887303ac3498da108ba362a030c061087236746f68d9108ba32f40d1870f0a3e064438e851d0a421ab425c83a1074e360466880d101922564472896512c60fec08f86bf099211cc38344398a3e149425d8d9480c3149c6f68d911b3a186c075855708ba0d3c21c80370e2e1c3c1f2879d0fee1d9c03085630dfa366c1f986dd1905018665e81a30a3e064428e835f24760e341d08cd101a2360401380c912c600f4981847508e60fec03089650992131c38344398a3e14842b7856d1a6244fc6c0436988720da43a5486ba0a621aa656c51d195934e628f85211a7244fc6c34daf809601d2652c4c5093a32926a3c51f0a42351c89f8d8e9b4b13146564d9981c209c263fc3f918fd322666d8a351b1131fe6cb8d99141637b46d180eb0e421c3c28f851d1b760f8430a860b191232142188c7e9b3336f41f98ded1b46365c0d181910a4200dc2b1835f071a36646d6923b074203446d24d9988b2366268ccd3d227e36221fcc3f91a3135e62d185dc87f3159401b835f071a454c67083f307f2149c6bc8dad1b4636646d681a30a3e064425484931b5e362451a80d119b603244874daf8a3e14841fb8a129b3301fc1a6851f0a4236646df8d889b33068c28f81910a3a148489f8a351a7a034466d803b1e26009c064806312ca1d8c21c874a9af333846bc85231b4135e68a9851d0a4213146c584571af2032466b8a351b0e0fdc27e842b193e175c64e4d7980fe454c1eb81a3032235e40688a351b0e0fdc01783b509fe200c3ba809e9b17131428e8b448a4f3654292c5231b2d0fe68a983f30aca00dc1af8ce10346147c0c8852124920e840688d99197a36446cb8cd11b02362c06484c9098e13a44ac89630a4a149c1fc83fb08e611d486c4d998346064492480d10aca00dc1af83a119c214846cc8da31b4b336c0828d889b33068c0c8924901a2159401b835f074233842908d8b098a334c6c180c907ee13a44ac4d8b8a3a2d140d18191249203446bc86f70a3a148427e8419193d35e628e84fd0dee25ca68ccce1034606440cc851d1a2e343c0bc8d11098a346454984571a2a492466380d1019223e268ccd0f1a2e338468884c50e2e147427f886f0a0a32bc37b83f299ff156401781d499bb18a4070829304e11e5e1f789868e0f06d43cb8706996b11c41fb8cb4995312cc28f849f195132d628f852109523242082c0c907ee256c4ac40eb81d615946708da5069e))) (q (ReplayFast.packedGroup 6 0x28d429a8d2d0ab2320402584b70a8a14f4083819f0e3a09d414b8291057e07ac0e9821b04461e946a5884d042621942c48d8d144208dc654c42711f9320651a8535096e151429e86070c1628846c644558a3e147406980d908aa333a510c6f70bb90dbe10c836e8a6b351c36d8a350a6921c66548a208db7147c28e861b0c3a333c8648a288a6b343c6a385570e1e1c740788031050e14d467286af0d2a2b840e9829d0f5226dc42f8bef199d14d6696804b1a8e1b6c3e28287197607ac2ab82231a9615a469c928510e21eb429a821313f11b6e2ab87a31a1e1a3e0188c808a6b1fb468744b79fc234b425b868f1a1d12de29a8a290db63394387871d1996327425b8d470d5e1a541478ae0896f1c3c38e84b70aca1ad497c4ccb8a6a28a44db8ccf0db63394018855903a61eac3be8cb9096e34e265cc0d908b641625f7c4610c9114d67f08d2d0096067c38e82470a6a0afc0f845359fc234b487e85352301159e2098b3c8a6b343c018827b0ab2086c69689f90446352c109807d03aa1e8c83187c503fe14dc65d41078ace15bc2b6853517aa3f840838d0e8db73f8469a41078ade15b429a8bd5020e159c696868f84f60a045148d3119c914d62b7856d0a6a28a4083827b1a1d14d636d8d09092215b42b7870f0e3a14d467286b502721a6451045358db612442b6856f0e1e1c7434781350a6a351c3568693134514d6314856f0ada26dc667868f01b21b6c09a8029020e09d429a85670a3e148465c913f219e2fbc01c80190ec627e43a5827100fa0be46904cb99a5a0a9c137801925f528a628f852114511b6e2b6856f1a72041c2b6856f0db63394140868e8db71a3c2b38ccb020e09d42b6856f0db6351c35485650cc218a413d8d588db70a1c083468f8ada15bc68741078ada15bc2b38d251a72332c696856917aa041c6874569874e00d46d741078ada15bc6b58d470ace349469c8ccb1a5a1b6c65c856b0ad214ac299851f0a3a00a40e987a30f561ea43e2880d0efa217c65d8107199e3554227410781b21184220810708861924325811f0d1e1aec8c64d6b8ada15bc6928d39197a1b6a6aac01903e132ee14f82a71ab2035c12a4cb98a3e148465d913f1971350e91e81d29a4b350c2b6856f1a4a351c34984910e3a1c3c3568d091441350e38e84910e1e34943568d09195134d66968d3180964bea692c56d0ade34946708cce9a4b342428f8d251a62127c5f94d319a1234c42b7856d17aa0e7c2b28d09092214ac2b3802b03a61eac3be876700ca2fbc0048d29193a00dc82f4d318db615b42b785330ace28d469690fd00964bec14f8d5901b609543e5877d1a1e34a601881069a4b0a5c36d4d1b8e421c3c30a4d15a1321702684c56d0ade342468a8d469a1315b42b7845908ce34246674d158ada15bc6708ccf08b6343a36dc56d0ade1b6c687c06113f134266f68c9c9453356489f8d248db71b6c2b6856f1a72339409b871d0e1e1ad434c851f1452124c51046db8ade15b4672851f096e2f5436d813309720e841c6856f0ada2f54014852b03a633cc3d580c90ece01a2667c51f0a4234d489f8d828db71b6c64e44b7874e1c3c38e92490d5e12da665c51f0a420e841c14bef8a3e14841c190cf071a00e40324bd58a3e1484667913f19951b6e2b680f10a3e342487f84b90d0e2fbc36d8d0f00560e845ea8cce9a1f0e3429581d30f4a2134305858e9a131c3c28f871d0d5e12ea683c2a719d30d041724ce58a3e14846b5913f1a5127e628f852113f1330e2b0929c981f303c64e8061141e33f265ec6a921fd329628f85211081303e5f78c9d1bda018401b915307da33d467b8ca5181e43fa656c7690ff1303e13a86a919e2045413b80e119d92fbe64e8ded0ac201846078a0f19ee33f401b915307da0d7c67a84c517de0fdc6568cf297df14742908bef0caa324c27e8c9e981f32746f6856100c2303c01b8a0f22a60fb467e835f19ea33dc656c3a1194b33ec22b8d8a981f32b464e8ded0ac201840cf871d0a3a1484507915307da329467e92f919ea33a46798cf705320fdc67682c3098a33c41508c0e995b148428f913f193a0a6c652cc9d00c214742908ded141e454c1f68cf719fa33d467984c507ee2fba64ec06119c92f066758a0319e928ae2aa907692ff0b4c8e4813c92ab366c2628da68e9f00740088110840310645d9406180c203ac3a78a2b1782346c36d82011bda369a36dc51f0a4215bc2b6895484031474290855914061fc436d82010b220f341eb897f005e07443d587a50ee6213494b842b0b111b6e50187f1005e156436d4201869e418c3d082010c42186c1778d6519ba370a4bfc38d12fe0e3c6c64c7f80761d925e0c0610e9e2f045154c758682090a5e0c0eb0b2a280c3f885591de600bc2ac885d0f5a4b42515c06114061d3c6848a030fe235540758bc118ea31fc6a88a2b0c1614142e3885d0f5a429464bc27500f131fe1f5851d0a2931d628e83d707d214546a84a2b805e156428e852114552f06017855914061474290815d02ee35441f48a2b83a21eac3d387732132029403d83d50b223bca3f8c219042635523a7c0610b930fb44c343f9868209142eb832685170fdc64b406180c20fe43f8874f051617241f0859300fe00bc075855505ee4b424b8c5551a8e0dbc1fb896390aa41a41ca42f78a3a) (q (ReplayFast.packedGroup 6 0x296a051c989093e2ada001c0a70006028a8c6c419175d45ee20b8b82845b08b430251578c8a190c5e2514781ca09ba891cabb166616fc5ad5107809a0e1a87dc61d01ae095a871c1090016029286bc0d706d1433e00b820c89eb1cbc27a50c38aba4a3a344cce10d1102b61ed80aca157128c9544d6b8cf635aa84fc55725a50ff601783fc9fc715547f1413f894204fa83bc27d25e91f3639487cc9de715547795065850248c282fc72b243d05a60d78168a0b31cb48f2488fa472223a5eac1af17a9414e01792d0896f00c425b4a218ac2288207bc27f01ed40fe2aa92c89fd30c5c93f4c6f896631ba7f0c4f322ad35d610b8d749e2700ac36c4dbf8cf648d26dcc50d241936960d6917c9b3702dc86b48cb8a3a40fa464c8cb082623226c5c31f1b030c9c0a683069afb10645954d7580fa16540ff4d6f89a60f4a6b5c54f0bca008c1be848c9aab13a48ea4d4b8d06479a3e6c4a70f99342633682a2929734244a54d47829e138269ac71b0e2a18d48924d319a620e741c78e329a633fa41c88e4e9a431b2c6904d2d80aa0e12692c193031605e2690c14f088e14342704d0f8b4a0f52684c427084a104c4af4d078ae60e1a682c051034933ae20e842708262542672c427084a10744ab4ccf894a12c45084ccb822a05e265dc1bd0166069265ac0d71035320631682709827148405b81a4981f06cc09e4bd589de14a244ec89d0aa125c624e897091a3127c4684a9b895213fc7944a858bf61542540c7150f6929f6314865a948f1cf43564a258a3a477a27ac4f50d7647bc908888902f646da50ac1bd219528260d78166940f06b48ae49718e66486a1f4c3db07ee31e21b4c61d04a90bde28f851d140e2822014c2f7069606440cc851d0a4200a46708a2519f63684030802d01e203cc52381791b5a058c50a897114fa365450183cf130e353c03d8db3042e0fa40528a8715020da43b54a7d898a0f7c5434a1580c236b40b187210e1e148450a8a8b1b2a0fb430a84171529291e390870f0a4223bc21d83f11b2a291c6d94a2599c20bdc390870f0a42148c5128cf71b460184477843b07e203cc6c88da7148f18541fb860b1929289629182f708e2291c0788061181e33f468d88ef19ea32d45124a4785ee11c428f8c9d01e62d0a514c98707ce36ea4b8c51f0a3a2a142758a9a92db182c1fb84711935259e238924c92c7105c5c948e9893a2d0a048c629012121ee314865c903700c4927437385022a9a014c2f70e421c3c290887b072e00f447480f300520dcc2d885550c2a4b243058851192a1d9c20c806286e723a443d924901e603c417b81a303220664068896307ee206c4778a0102f20fb468083731b75206e40d8cf492c70e5c0838521260625643f7842b109615642c448e980c2303c680806110f6155417b92c91096214c3f787ad26060fdc67a802b03a2280c10a8cea90f7492443d8061198121ee670924919a60bdc0188cc107fa337c474843b140221ea474c3f107da330443dccdb142a334242dcb39082e2d1a40dc0c912191d362b085a314411b6e20b8a46896f0a040e94433852e41721d9cc950832259a02ec4c500ba0daa1b9c16311d10dbe009835e83b70fc44b640f781ae18748328d0481e70bdc079854121f6159453e856311de076c230836e81e70bdc079923b006a1b6c82a88ef01ee119c22d81db19c20dbe6ce8d031b8608644b840f78ab2365467d80f71b65076e2ac8cf71b22369c07bc3f712c60dba079c0f105ee147c28e84b711de40bc07b8ce1089e004c1b0905507ae03cc078902f198233446718cdf0ab2086405681da81ef03c481788ef01ee334c660846119c610ec1f88cdf0432216a07bc0f1205e23bc079c03d072e139c1a581070ab203cc95388910ec61da43a686870fde214c3d2930306e616240e984970cd61cc413a8287050203dc34d874b10f6206c23584330f420ecc8718d9c81e715640838135020203cc0e987a30f4a1d2c426858b0d0e43fc6ca807f19f512de36d8a2914fa12dc22f8cd30ab200ac1cb803d17aa01940998cbd1add2f563b187690fde214c98192c907ee369c2e48d90896f1b6c53e810719b615641cb84b70ec61da43f788532606105c2c444b7997a12da53eca7d1b7a11846d14a7d88d2117c6d44a298a3e147429090c919c2113c87d801d0a960f5453e846919c635a46ce8559005609ec1fb8a2903a529f66de8cdb1b2e35841fb928914534c0c3fb87aa8db71b6c6708a291b7a119c6d64a2988d211946db46db8db627e6232845f1b411b6e6d1845b1b5912de6ba8cdb00524a6217bc2f71a1d11561d0870685ef12dc5ea802b0ab2147c2908c811a721b6c22a8ccf08c2117c6a382f70742159495d838485ef362421d88ef07ae0fc44fc8d811b1a0864968807f0b260bda22ac4550a3e14748648ce1089e43ec5148d47002600642a3827d08d24bd48678d89053e34b40f9905513f2086c1118d8d10ca352a36dc455190234e425b8bd50056156465d81d30f52217c6098ce5197a351c36d8a7d0c91115606c80d708aa333c3198a289977320469c82870502351c65e8ce4990312dc5ea81350a3e2dc64ce8493133514d68d281d2896f27e451a8d2d19021c843878061197612dc6c6861504322dc413d82811452341c67244b7997614d425b85470a7a4a7265dc061005a) (ReplayFast.packedGroup 6 0x31ee63d8ca09a3f124468f53a99e1209ec7c953a782fe0bd29d2c63d094e13f48f153a389ca144a9d0d08124394ace02181e0a2d314248b450a18e5212cc850519b85ae12cc9ab487390e6466a697d1150aa1347e99d849a94d34e6c01149498bf60dd4959494581da114a49cd1fd19d6252249bc9391a3e0b6416889369273251447682cd12710196697806494c729a4531539fa346073a9cec02f1ce94d9e212936698df1c8c390871b058606949cd8c6ea39b14148e6539b8e461c8407292d0a7331ce419e5397898212129cac57307154e4e314826e9fd702dc2024c7b883e105c63d4e359fd60e741c78e349fd7395c1c88feaa72306ec0d781b512f54e3e6a5849aa69b1cdc9a64d7d8ae60e0a618c0fb1889302608f811d181130be6188417083e30ba485cd7d271e242a84dc7230e424dbc999909aa71f1034484538d8826242a9c5c0e905f609aa9c4c5a704194e1e2818b2ca70b02240d253838042153c2294269804209a48925381825a453c161537f8be64df6188820aa6f72c342068b0aa6f31a5480e537785b212cc2818474a6eb03ec284872d09524d329b9c6bd20b112b616c84aca6bb4d743c04873980a48ca256c4ad10e54c4600b83868e0718fc399870282d314149888168a6e306e4918536f8b4e082a9b6c8230fd14d1608f866b095a0b5c9a2536b809204ba534c0f9020229a29b4c0fb15b14d9e20b89f6a6cb12ac0bf912ea6c7194431a512f81f644ba90fc11d0cda487a7f3c72d1fcd4d86213891ca6bf13f423a535d828a1d7294cc5470a961812439c0fb0366142443987e70fd21e143c992988b97047433685caa6b70b4c5705359857e0af409490aea6af1cb407c850526994d5638a871b26a70994969d35305852efe5df92d313754d2e39481af269543760a190dc9fcf06d4254810109fa3f9a9a9c193060d1f360da87cca6a316742ee534f838a072415e534d835214a441a88330f0a1e3494cd29902794d2e282863f0e071c0c29453498b3a177a9a3c02b0eaa3c4a542c5ff15094d0e096934324392e5e391872120da044224ac495172e2e7424b8b94a68b040432185caa68718cc16152b3a29e4872095c48b090e04ac1c34b79a5662de28a7c1c90c6615425dfc4a725a626ca5ddc25d057d12ae25481b501f6453c89044a18716015416144958956128424a8bba89572ed42558bbea683160c55d533f814e269c99ec9b3020625e299dc5e509194ce63138660a66f0c2455553358a16138a5eec6430c7e2d2a490c4fb09fa2eaa48ec92108262472381c835106621dc436869b0e062f7297fc48d25fe121a999c08504194cc622884e4a65f040452447958f2a059a996c11f23154cae3228ae08f3348a40a18798a65318fc31e8ad88f331f6c3cc42f38d7a0bca8e6d1cd24652e86994841d08262e82994cb93081a2e4298cc10126314c9e28081b517ed4c960da87cd0c7a1c0c82c532381f605aa2e5c5cb0d354c8617c820aa63f007400c80c2a63b04b41614d7d884235f298dc1a90e5214142598bf7a39a1b92532c12308ed29565fb8a5514c92fde07c80fb17ed29560808a94814f4c6c0538a54a63703e407d8b6ca63313f4826531388564c4a98bc11d023e2bba98ac2e10d5d4c4e20b8920a62342dc294530f8e662d62531ca6301f62f62986c4a9152d4c2e01e9255195b32b40315309809a1012983c7b309a14c0639684fd0a514bfe0938452999700740a58ccaa2bb06bc8ae52fd89c613740a98450994332842068c8c82cb047407c8164a5f7456460752f98cd611e20b2c1a902ca04f297ac56d1a65329e24f8ca6a1e700f487992c0a5e741b409752ed8cda0b4434e52d7977a14045d152d3895212cc5dd5179a2f204f2968c0e903494b3e0158f13072e00f43aa52cd825a0b02964c02b005e376a2e1c5c30f4d13462b884d0a58712cc3fb4fa59e5609ec7d252bb81d231ba958c02f110e4a5a001c02f110e000a8ecc14523b247ba954c40d166504860908df504f6387a953c2f9053905ae0b5817b02d94a8e01881d0a53f040c897529d828644ba94cc17f02cd4a4693580570c06341a60acbf1083224d2496c2f90645236e60a892d11b20b2c46d492d85a20b5c4964c1592722b8416488ec946728cc5708bdb05a2274a519ca3305ae0b2c4ef4a33982a0b24519528f9226105c485528b882e2c32944c05303e14a164d08b15059a2bc28c5c1b323154a0e84082c2a503265407c8a42a4ff26845ac84a3169948d64d084a9168d32c62828474987748d451984a9196130c6618840d187549ee4f984a9188d49c60ac8306a4d7015c8575265882630ea92cc5671649493e14b92458d520bb2828c5bb0b7a2cda4afc56f087e41442c447cf8e6a06cc3e7495792be10344ab523f883230ea91ec475188948d625984a7143d48c633687cc864b05640a7832489030154240838898df0bec13849fb98de27ea90fc7850fa221dc684813d04fe1a6a90bc76300c5484625c8453091d483610691e78022005c03a51e58096012416151df85a62ab24dac49d1369475616b8aa68fef26ec24f8bbe8f671ecc3fb87ae94bf2e7416c8b7e8f9f297c3e7833c93530b3c4d451c985fe083a8dbc2d11551469e25789ac903b207423c519f95522af41688988a1e743cc03151938d2a408a52dcb6d177a18fc5dd40a78202))))) (q (q (q (ReplayFast.packedGroup 6 0xe405985f50bf20ea49358ca1111a08e438d91750c22031418d871b058221e41c685f904ea0c445e686f926de4fcc5df488d807208e438d80b3007245d41758c1d0c220a542fc937d145e0b142fb85f50e461c842f38ca10b8a05f418881d725224f946a58cbb093638d49c884e714d6443c4468c2a983b1c6c059803922ea17e42fa8ca1075208e4935817da7e20baa059c17d01663cfa0bec3170166124401c85f70c2228bc273817d261a30662098b0c82fb139c88740b3863600e4059823919421844248817d179b22542738311275a21e49ed4895a75a1c5438686fd0f874f44328417d8e2a1c6c9d6861109221c341888bbb0582225432c86fd09ce30c48878a40816700e411c8611092217dc1628a2f09ce0c4405982eb096a0c6c65381a70a16443c572911d13262bdc588817d1625069e887937a816700e42e285f90c224df41888a2f09ce0b1411c87230e42328424885f70bce0b7c9f881d727ca02cc65d829501a2069c535910f111a2e146238c19179630d439981f7015e14a43e1821e911b22344f98c1d171a2f3407d81f71dea0864734488d911a1ccc41893650f7a27a44df80af044129ae8878a7514d629b453080af04421f0c44653f18e364fc29edcca718634474887899315ee30c458b4ca788ea2902580c14502862c02513c57503d9287e6538a1f0926289a653c4a9194d41f60a180af20f94f3e5848b2705b226529e5d0392787266c2598b48845b15d4116530da21e2c224b1c963173500e618b8038a55315641cb803d0ea900e601c93daa2672ab44c482d9157900e601c8317018a372411e85b3062202d406881bd071a09d489992a90b6d44ce5568989146e2aac8998ab480730c5c01c85b3844e08f201cc317047a180c9b185b3007237247b8871b062e4eb49864f719d66084c7b852a984324f0a2d9c71b0b664f3a2dbc2190b6d21964328e08a53b4aa459e4f8d882e2caa7c1cf8304263b624ecc3e707b63b0a2d9cdc9007203144ec82e3047a089c18d82e3092228bc273838d0dae09d49f493cb1f1a16f42d94f8d8caa0e3413a818707424a747c68754a7cf389c1ce8fd2a7b708f43018c5398a64f1a9e7d17513b14c3665093daa4b32d6458a82d913413cfe9d684c0807300e418b823d0c06314c01c8317047a180c9e34e4ba6ce27f225ec71b279212f209fc1b3027d314e212925884c34c3462e40398dee16742b185df07da0d4c9e78dc91e7e1714650870d018a1c6c18d8317047a086c3008603016a089c04793fb0d620b049f3887904c20a7401c914f1bca392c42d426186364b8c62940398a9e0e3481782611ad6008c01c80630ec6411c9fe93ffa072216a9fecf4d087e3f4a9fdc3171b923cfc650871b05120b0c9fcca4705d535060418d40a283116c23290109e43119c23184591e410d968a083649e7f1bdc79f53f78db6293a9fac4e914993cfe18b871b1b92328479f82c1018a08f4301822704ea4eb41c6887926c64fce9f98dcd042638029f9cf8d27823a041098f3ca79f0fc49a4c56326913cfe4ec82e30d0e372436b8275052a158c11e80b501a206f4113860309220e3406283a1279e185c79f902f26c63e340e987a910be191c6ee82131c1d3cfe79f93639576105c5594f3f9e7e3e362ac855f1dca084c7c64f3f8eaa4f049b1803d04263cfa9e7d3cf17ad2ee65dc8417175927664ec8dc919421c6c11982eb27e30a2416150c7893e326a597d0c7165d4fbe44d849f11754fb64cb8b3505b22c2a9f3d3d127cd4fae2ac902aa7d344745569135146d4f9e5eb823ca7cb15d485753e38c0608f29f0c575045642ba9efc56f1a65350e6a193d8940f0bac503511d9492447458753dd882e30d29edc2c110f14f6630d864a98db31b420b8c60a7af103458e4c7f8ab231fa9eac2c305d54f4e30189d88ca3196432848958e461c54390871b112919463289124a7a322e446084a7279f22e4457913511414f368878aaca797443c58a53c985d60a2498e53c7964a105c58e4c65881a31929e2c4af0962268a8bac655148d372611589d9862e08f22dbc2151b910b3e16789d88b6716dc2d99175042a37249e1d3bf042a39fa7c5c2131f15061e0c38ddaa78300ec3aa537d8b4e4df28c1c21523054efe01d93b8a77b15643aa539b8e1a1c6c9cd53bb882e2846648849f14214ee62ae875580561d540e953b787fe42c2534c1c914d14d8e01e803b1d054a7601e803b1ead25163198944a4df01f4109926e98fb15740e94c53851e4d8a503ca07053928be38a870d145d2de62778c7c94e7314c539929c93770b445ff49a996f226a44dd527b9d660f747e3526584323f7a2e5c2d10b9530c60a1912e93d749ec25989ea985b039c2274a5f94be26b2539c9f1186229ca504c14509de2822614d265185230b2932c42524c94ed62ac92b0a6c71c5438d9362a61b105c62c4985a61a26129a6c0fb26994ece06b9076a76306cc09d53af81c2044210ec1f704394a765398c1b253a3112614c417185144b6896852893d7129c4f54a9b81f62a6a431c8630c1d4eb6386871b27571954357539b8caa1ac25cec9bb09622e72433c7390c1e219c8b252b184264ac29bcc39d1ba9469e9bc90189943062c0cd80d0984b12cc8d347958d7a050c3ca86e2940f4e6c13949e7836606b44c2416d940e05b44f380fb1849) (ReplayFast.packedGroup 6 0x201c3fe53f98bee4fd63a18614a7e71d0c33b86aca75b01349d653f1803204429f4c3a700ed01ce01a83a300e54f8e008806ea7b70a1c50353d3843608fa9e8c28718f94efe00c8450a75b0e8c03a53a781c6008a697c3511a5d47f61f683608c43202442742558c420952877c02700c531662fb90ef23fd24e649c91fd083231629cdd36f25261ed29c0c64d0ca62a129bfc3350cf21c921d7c08d075d4d0e02b9342a6fb19dc357537b91fe017c4c653438af60e1a995c67f091947ce18091f2a60f18b413652478abe491a97cc63d265518be317862b0e494b7633d87250c5e123a913c2871035447e60286e09ae71894311872486cf187406d836906ce11026b8c6c9060d20ae085810d22791a76057911e8c1335cc6b881a4898f1cec0dd833d0fce21dc335869d0d36047c96e858305b219ac39d81bb0652105c3048475067a1f9c3f187851042210c6078dbf244e187c26380d9007a20aa96ec2d922b14b3633a86730aa14b0e3a191430ce61934357529d8cd6128c34e528386ea43340cd84088eaf1d5c83a8394a2b331c48ac90e88d37047c3358735067a1f9c3c2882110ee303c91384610d3536fe08f84a325f125c606086031b7e101a361c6c70d861c4c25a8a470ca64bfc1bd90b490fb1ccc16a887d12e149be39e86fca3630dd490450f185b243a281bc73f0bee470405b8d9b142a01348d885f70f6a1cfc30a85cd206e43c4935c1bd0df605e2908c1bd01a147663268a46a36306f46cd80b70746034283ecf9304fa3f5a034c73f0c29019e33b848c800301a400080669afb0e0c6be8fe98aee1c925eecbdd1fd1414e1f990118ac60d7a7f4cae1169219145ae4f3f8b062b7a6e4c1c5046136fe5f182309b7346741614d1f8a7a0d7a0dbc1b70cc9332632284f108624042635c56125ba1772028c051080530ee29e85450bb901461c480510f6901ce0268072985706ac04991d8977700dc1ad4b978b3e1772151c7e70fc61f443ec93a705452d8638a87090c2920060968d4b20fe23a49414029805203aa3cec03b1992073221ac34f076e200c400800d086a1e72538c4ff09d229c254ec4ff09d22a72539c4ff27e908b62d3822c94d319f45dd4a5f8d064d0a503c02b0ff526d62ae9052930b1a0c96648e98af649aa3e1c1271b7d16ce3678db882fb00bc63540b3866e46c201cc17d0b664e6c059831700721c6c8f38c53006a01d4025804d112621e468f8485224d194630185f7047916ce059817d1e7d05b637b829c816700e41d1870d14be02cc0be93ad00d60c5c38a871b02da21e49a783111a964f842d985f90ca24dbc3e145b38e2a1c3411e85b3130a19643e1c31b0dfa139c9e58a6b27d105b601c817d275a0e8c52f80b300da01ac18b8275018a033406793e102da0f5c1a888e90be617d42fc937f11a20c6c5cb87c30e360a748a78487279523a62d988d1177e23a461d416d87464eb4503816d136927ae1f383db1d5505b62fa85f30e2a1c3438d934f0622352c4f58651090a0c6c37e8bbf141a139c0b64a0787464eb411e85b314d226d650383608fef1fdc96189b4940f150432c831b06222e5c5034a698c0618042fe87150e1a0c446a589eb0cb20c6c53986fc945f1ccc29448e99ee2182c88e40b38c2205f49d686f7016600e4036806b02fa0c5c18d93491b920334067823d0b6623a40c983ed011e2e5c534829c93d71c6c9a782bd04ba15424c2c71b10f24d3c15e825d17ad23a630183d7007205f418b8275018a1c6c160887911a20e8c24693fe91a33ab47b584bd805e49ba059c17d062e08f4301821b1b9200e437d831b074a0e3438d84bb08de4b3443c80b31e9e4c1c7dc417d8e3605f425e9174913f004c00c8074897b00e444f8c5323ce4a745178c2b0bea17dc883871b097200d403a85e5003248420becc2b0bf24a749be8a2f09ce227c01c8bcd047217dc162871b097a05f49e4811b09362d8244fcc2b14be4a7451784e70bf24df401c8bcd047217dc162871b22ea05f49e4811b27962d8244ec89d11a2227a44ec4b3093a22720b6d039272227ac19d87e90f2623a44c2809b02d92d861888a6b26f611d47f48b7b16c22e0c399832b20f94dee23a8b8ca53b1844615d3d3185512f618b84bc98570a5c01c929d188a4a7401c803518560c5c517871b00ea0064025804902fa291c908c03506b6449c285854124214a769e9929ca61b4f2c535529d8e36297c8ba8dc9185628bc162831b06220c5c9e485b314e71c6c8ba84e727fe29ac53952918b4a0f3288ec219042a3a627c5cf8b1dc529ce23a917b14e53e36592841f16353e0e9c0907e98f3109420e841318f130ae18b8c2a98a7005400d807498574f8c61548cf882e233a622c04d1a0d30ae6298317185530c662284a913e130ae615871b0dee30c49fc4ca794da13bc6214c3180720c6c1448dc900da167438d82df0586064c0cd85b30ac6177c1f6808f27a241025cbc033172d30ae01c8a5f183b158c8934bcd80964f9252fc3a7007122560b181090016027a446d29d083e3e32059d3f709fe216a01cc0b30072328444682390e3645d430885f90bea17cc13a80c5112a297c160887913f63d349f38fd5277e389a52fc71b22ea07149488a271a960c445dd849b26de154471a848514be29ae8c18f82912b00e444682390c2229ac18d889494d7)) (q (ReplayFast.packedGroup 6 0x15dc33b838a991319dc2454bdd80fe0282225c37b024e122c225855087970f2c3da4b6f8832285a5b5c5f72729016e1ad805b06b12d9605b941096c72abc47e805f13112d7e341931c918f0dd4a0748c58da20c1a403c56f25891e76644913e8c3b02342d6820c87c318bc22943698aca198a0fec7ef2605077613a8bdc83b34e8484641a1841202ec9cd419d8a7e152c33140a5814a33e20c7c565100d02960ce8db1031e353403e821903ba00bc0d087ab0ee60f9c05241a1833a26d46d8418f833a36c410c802f0aba06840ee818f06660cdc19892931b260c7c03f83e10dae46b20cec18f253636d40ce81d90abe49a46a6818f066e0cc4463925b16d6175c1208cf9018a4ac20ecc18f03b218746d541d99b6a06742af92691a9a063c38c8333066a139c1b488c716ca23145b184eb03fa07645b781cf23da1e8c8d08d5c86d3063c9348d4d066e1e745af41dd831e0ccc19892e483430ccc19b85950b2635349498d92833b063c1998335286d063e0ee8d5d24f2063c6d58d9f04ea0a441478db51a26157c018845d01b2350c282881a831f07746ae819d03421c440c78197066a1c7c1988369051250e21b4c1dd1aba09d419983350aca18a467c8273002641548848db119fa364a0eec719033a06840c7819703ba0a5430482a119aa36c41b4821919f1335638c818f032e06740d081dd052a18241508369118f49a46a6879d842633e20eeccf9287a36c42b192691a9a084c0ee834d1b260fb42d085e3118e1bec1f28daa83bb33e4a1e8db124d23534109807d0ac6344c06b803104ea1c643ce8cd5006a50ec14b8db50fda157c3d1874b03ba010c2cd8d851b260e8c1f6835ca87b33e4689803104ea1c641998337214a08642ae87a3287a3534949820b0412364c2c8807b069a50ec0ee82971b6950f613a8cf9214a1e8c2ae82191a2600c438c807d0b2a50ec14b8db5114a0772a1dc719033a06840c78197066a18241508aa8a873182435888788c3b1bec92d4369866a2aa20eec7c50c3a035c3d0874b03ba0da2a1bc28704fa344c8f48d5ca82f00a46b951a98a3e46a28dac09b23694e9e11490ae93970bec139482d816e3284416497d80664e9a40bc9cb12f911b6294846d102e20ca9f1c72f028a13e48da53858cfa0b04161825d05d93726104820b003a3722979c53d0a8e198a867c1ed03d6151486752d1841202149c2524785c219e435a4cfd8aba33f26e4c5450a9609c49ac4dbda6522b8a6ddcad505ae2cd26d6c9452439368e1d391ca84ab036c12a4d978e362f341604d898d2a3afa6b0c5a107a535460d9869a9a7f4bcc0d24d3d8a9a150c2f1475d8eba2ab268ccb350b062cca68bc02f03aa498404e4cfd805e0864a0b49d993b23b641ee8ffc99b708c411e4cbf838e3722644d07f2079320e6a588e9130928a619a812525a226de33c82be84b7096c15d49a98aba4b2c4da49878ade16223aec33913511d66541850519051d4e03e874a8a730fdc58e4257802e4f8a01fc53919b633f451a8d89007e365c2e48dbb136a1e94426903f01d500fe01f855901d500fe67e807f0a72336c51a8d89069600bc12b81d10f5601844db875900861d743a9803f1b791d7607980ea807f50dc12b802f03a21ea442f87ab0efa01fc1a58cbf136e0a1c3ac92510212192c9238041007e06a40af875d106242823a9c7ab146a36241a58061136e1d6402180288a7333f429c8dbd0abe1d4c6cb8257005e07443d58773140635445148987105e36ea514ca031aa20f5c3b7c0c925611d4e29c8dbd0abe33f403f834d0ea600bc12b81d10f461d2c4db80608a7314e43a9c51f0a4200ec01e8d188a7333f429c875307ba365a3a9c3d7145114e667e876f1b2e280c6a8807d0aca33846d1834f0a72034c4db80db0ea6345a3b7ccfd069a01fc29c89b728711d4e6b0803719ba18a414981170626198a29cc02f04ae1d4c3b7853884af322412b80eb07320e746d6924919b532266448dbb043233f2644c25719c2368c1a78cfd005e084c6a88a030b4628846cb860701d600a4030807f0ab2041c2c489b7109632243a5425784ae35441098cfc84af36f45018d97287233f410c807f1b76168c1438031136e50dc2af8d3f1406365c1a687c50e96095c43f8d3d1913010c01d8c8884af0bbc17c82571ac1350e2af8d42a873018467e49b781b2035c4db54378c3a186c4dbcd61136e368a5fbc72d17ed50d606c84610c36110a93ac56324e950ce2ac8f132346434a52aca551341478e28281af23c520a633b8486903f20a440f535da6ba04f2a18c3370c021c920abc29b00f1054e0ab8152a85f222c36f5419898212ec1ba9418a85b42344a2907ea8570e84a0f541b8806506c3da5419a83210222edc5610bb550a631286271a8d222e44587eb0cc9433633b84b52199509e2b2865aa84b159454254238a86153c32d542185224232a0fc56506b150062b09400a83b35cc3138623033a122a941c70d0e164a0aa02d40506c1054e0a980229503064c0cd8a8109c9506e0ca840109c950660cd848ea82f02b485254158f5a31f2a09c4e50d9f1b2c3678550a82317dc3da540f816e1022a06c03706bd502e18b823aa81300540108110a80f088c4745405806a0ea2a01c03506c150062d08550a7fb20243f953fb8c221c92943c3a5250d201e1c683588ffb) (q (ReplayFast.packedGroup 6 0xa8c19e47f19662255450187f092ab08644aa4b319a0233dc10a84c517810f6628e83d9165a13a45984a8799162a242768a86991713bc2828c8a9ad30a1c6d44d0b9ad2347413e8d0a9ad30a1c13d8d6896f3525427f8b78a92b2a1c2748a829403152c2a085de87b328041ec83e519e952261ad8359001e14f41c35421852e5082532c67114c94fee30993faa8d73b9c1098f8ea8cb173c2ea8550a817147401c86550e7a1b1c37e872527c717442ec92cca35b0c5411e4f738cae193c2a84cc3a35a2d2425489a298cf08e443c48ad91d2352a44ccc67096627da149c0e1052604523ccd489024e122210fc21f0e0a463a0acc79902b2230a3ccccc31152229c10d940a82b3226c4538cc31152086c0ac88a1062a08ea0acc899036251bc45188a70156330c454832f012605641848799115905660ae86d7115e0c8c9f181591179330e66182c50392071444d82d7059223043d888aa9987525466188a728d60d0418588a328ca3dcaa4accc3114e086c0e488991146228411d8093068251b675a827d1d393be61438ef8a8cf07240e382771ed125fe08f897e9ee707240e38f6504fa3dca9e9c14528d94cb6251932c99874f4ca4a827528ce153c3a18cc321a9525613a854f0a861982a33d467116d163608e811f0b193416286814f2085015602a8d04985713e46155493a3a205e2a48c14902f1523e8878b10a91b02fc011548b91d2101c9a15489890e352c33d826ea5f703642214fe983b24d0c4c247b38e361c34357449982020b4c24c811f25f60cea2c7c037249516363d985708a57163c295858c90eb15cc7f4481f903e10c2372d1910dc91ede1f789808ee321d436e87710eea217c42e864b0a6e1edaa43c2131a2d521601080150229520e2519158a9030ef4a3850f59aba4fd2467c66b21ea4282466c8cf119951fe2a1854d062e08e42ee47cb8f96202c216547d9e82084c745547b80724702a3ccb5f05d551de33b84b50d6d1f1e0cb87c6a88312ec1d451cd835e47320b4c1af02d1480e0d79202a83b1d14a2054178e32505a9e8c03127a133ae28f941c927333ac49c5475844e426a133c54f04cd51660a89458a8870b7ca215473853645424e5c0e913954cd63639334a4eb156425b425b824a096a8ecc3ed24e917ee33991d8879717ec1e5513d8436229c89e417d8ab205f244ac02d1129473639691cca43f0b2c90f53278e5a4c9a0b2c2c902c9460e2d89182a2d306a48b4509b8b4e426a4a4c5ff12914d861c69360a6cb1ccc9b2530b872e4c2a344c6270d11099e33e8266a283119c8a050a1835242823e7c2cd0f9d51c605b87b4a8df07240e2811d023e22ac5af88ba8443458485d8220a7a74f4c453546d89f247c2a35c8a7043608eaa34c4a908e906b60d69194a8cb07dc456512b96be12ea44ec54f0392150c2a681c50a922d7c89582df113944ae0e481c516be153c2a1854d0a921ec444e48a7914e44aca32946788322262895d12b046e22dc20b88bea8cb44ac45b5463894e4c026b8cd710639470639f91c0a8c300e418e545f8392071c0c4818d060e1c5465f512b8182180c65f481f903e44aaa26c72b0b761b7a919c72b246505660ac944ca8bb17f4118545ba6ba1acc33c82e48e0712cc381418183ee17b40c0860ea8b3098c18351378e8644da607c49f181d515e111823ca8ab1a7c3528724a8a715bc2ac858aa8a31c6c38686aca89f19d42be544d8392071c3698306a897139426f86c70a354a0e94190d4a75729245878cb116954d763a186ac886319c4218520389fe43728f7c73d275542a690190a8830f16dc0c351b58cf20b028d9c72d0a511f3607d935c8be30cbc2f8466d8cda1f3227bc14509ee46d23e6c2d10f9944e635e81bb274910c62188a64a2231cb489c911123dd059e2778166a29b1ccc5ea4d09a29a28ba08cd21b02323422695cf6b04263ab2607c11f181d17c62f88d2a836f46cc0db507b9ee6084c75a46e18d761cbc37047c783321c923d8c6790579095615082550f8e1ec42b84081810241ea0b4c72d02d14ace276904c8ae315c495951b9867209127f0c505035e1cb42498fe1237214a2a24c4b91022123aa23c2af03e148ce2dd9232a88b17dc201544384b226da840c9c9210203a4089544185c219e419a82bf057a067c09493e10e49059e0a181af0e6612745ea8835106220cc43b87d90f1a42a40b3827904fe486a4e3c4b527e512be25784b3138d50fe32b86b2a87b32c4521543b948a32c459b543984b20bb2549c4eb0a0613ec54954378aee19dc92e53c38a0213ec5a54c458bee31129d0c8b909f622d29cdc2d305922b9295ac37b256a32222cec59d0b3e1c9298ec4b3023a0b4463852e589fa2cda962ccb111e14a9616b8ad09f071a0c7c152478c8a12a4923529b8c4e198a949c42b11f149e62538ad8a48f13f45fb51ad894e4f0a8d0cb4713422a6c52751938e7a1ad28c6cc03134136d6396850510e536c64c48aad146e2af455f84b3196136ae203879c924f46344934d9f8a7e4a9259ec41916792f865af89df81da41fa4e9c9df13a60b341648be09b27189c2294d85810a021c2d74d5d8e361c3435a43cb81760f2a6a6c64d0ca61542689d193203d33e63a2924698072d6416b8ade93a7274c16389f097b7265c2598b3493bf2f6c4ef82d31805045e0bb811699ab) (ReplayFast.packedGroup 6 0x14860148cba8a3f00a429d451d805218b2264c029240d131e014920e81cf00a4073443b80524742059c029016510d601490da87d300a444043ad805243e21a7c029111d0bde01490d0854700a48514217805241ca0edc02920d906960148724832300a40d2415f892627b20abcb710952127c5a14107880e471a082c55710d61922079d219150d035606a815f021103ae2a3862b23020b0a050c531076d018629b8533076e001c1b8403f85b2131a014c0a102ae00fc01a905503b6055c01f810707d6064403080f308b2076c014870f0e3a03ac356869310e103ce0308157007e041c1f580a1146a00a4390870f0a3e14846c78dc31b3a11c41fb80eb0c2a182c64d406182ae00fc08383eb014228d401481051b1e370c6818d9d1b520d2c1fb807f1bda0e540308d1d0546200c01680eb001a010c079410583b600a4387871d020a37b40758c9d0d5a1a4c2338870820b055c01f810707d604146d38d9119fa33da0edcdc10141041e083870f00521c741a786ad0e421854075852103b6182c6e1869318f5076e083870f00521c741a786ad0e42185428f927e820f0d3c05080eb020e1c843878615146a00a428e852105ee36dc6c38da11b660d2c30d860b07d2365450183cd1a9e33ec2c8821703b50d3e6d180a0852749b467f41db9456215477941a3a14a00bc93640618a3e1484508402982ae00fc67080a10a42492451a80350aca10ec82a835f22120f5c1c680eb0052346c08381a300c200b414981db1b0e36cc6ca80430b261554305807f07ee10d464a4293814201642648d911b4e0a3614583f70ffe1fca0edc0a102ae00fc51a803520aa03ac68d851f03b60eb46c641db8142055c01f8ce1249228d401a90550aca4424075835f1a36068c030845b01b20d3c0168029071a041428f85210fe2010c23888ed0ff200346488bf30e2e1dfc03f828d197235b20d1c51f0a4233ec6808cf519ee25b46794191820a36cc6ca8cfd19f502860d1802b01420414075810721fe064438341a3820a055c01f8cc111de33440d18cfd19bd068e0ab81db007d06461c686871a6502860d181910c1203441498cd7005604140ab803f0a3a14843db8cfb019225446ca8a030f2e0fac1e78a6b1b6601ec05092612149254606487b7020a055c01f852119fa36cc1f8843b12a236dc1fb855f278234e23dbccfb02ae00fc28e852107ce0f746d987b71b2928163d2884d25810a4e1c6829301d518263048a05073203aa502ca7b19c62814082868701d600a408394530a4a214c66387ad152929ee387851f0e3a18dc53d4a95820a055c01f8a0f1982429466f46098c122812546c34105d518263438609020a03ac0838a8b805634ca304c39f01d5172606492a888ab106458641998a8e1982082c27502ae00fc8a88105050e3272082c6090a3e12e40cc8157007e18244778d9d1a0611542e481a3032214841d38a8b01a2041222ac60908aa066468682871b1d2a2e0cc8ce3050e331a53dc6ad2795182613a8157007e454464e860903321c3c38e86ad140918260cc82871b6d06660ab803f0df206649778a7b04ea1c84387851f0876159433183f101d618a430a8d651abe0eb63058a1e833f367c510411781c2045a0ccca8b0e3a1c3c35783ad0a3e068c0cf819103324f2c25d860895170eb453d8d5704ea055c01f86f913f129ee13d8a7a91db0e4c3fa48e791ce12744764a7b993a055c01f8177192d0eb61d68281193927e63148368875b0b1438e870f075a1abc87f82c50e3a0eb438789f90d62281628f93ca875b055c1d6803e93f30a0c6db405da0d2203402e47f588e21fc43fa924c936726541698b0891f30c641224293873a0e3c1498cd68fe311c43d745c98a3a147c68590c91ad2344219ec58314a10a4e6528d8682af055c149851d149213bc5a24157867a172422f829302ae327238bcd5b07ee35622e4c33d19c20a4c2e481571a21172619e829319c227e49248cd319ee068c0c8851d02c6032406884e911f10cf63f884e70e2e1c3c37e85c906791fc614989b30fe228124d9c4e90a3a115e27f83d989fa2a8219ec293067a0f644d983f708ae13a427f851d082629ea4d9c9b309e62a2a1eccd9d08ba0f62545c51d0a4213fc54644579516117422b8d8f074236da1eccd911bda0f62545ca8b08c60f646f68da10742360a545cda921ca363a4d9c51d0a4213a454643d988d2327219ec2930fe228141ec85d7136613bc19e49b387b2175c1498521152a105c54549419282106461a429389ce06640c8829302f11fc628e84ed168914960188d328547147c28e80d301b2113c6d4429381e20a4c14a829b0e1e147c38e80610d5e4f2c87f8cfa85270a8c6f680f109ce1c5c387851d00c20a4c3f885250aca158c37e8d031ec63402292c5250a4633ea292c51d0a42324c0d181910a490a4e6f680f100c233dc28e84e908ae117467d8d03197a00dc678829315ba09dc676497f8022007408a47f18fe225fc26283d900c20fb467a497f80c233da4b9c1b312fd0a8e15184e90a3a2ae2151c51d176e13b45de84e7032206640bc8319170a147c5da831b16da1cec1898b7d0d8206ec1518b77033e1c740788973057e091c85449738a3e2ed416290e90fce1e1460789b292cb13f42748bc292ab259427e8972867b14742908d6319250a8e33882c70492)))) (q (q (ReplayFast.packedGroup 6 0x319c1758f70a8c30fdc1ca87fd085951564f082190271512e4cd8993226a25da93dcddb07ba391a4f5c9eb24f5511e6e682191c5918263a186ad0e3e1822a1ec2091a2a1c82a1bc995093e2c82304c7430d5a4fcc304543180ea479c21a82ff041118263898608a2a329ac641849aa223444419a90e505fe4542888c33504161c842d5911085ab26344c982d513454ff610c8dd4a7f72b8c4d282d716b94e3e0f681eb0a7a416a7b8cf7104320854747538d825a1a0c12c82c2a6ff078c0115311841608242a29310a6c317342e990b51eed4c56375859f0bc530ce3a186eb0ba634049264b7196e230ca984c2d11201356e47382be93c327846ad5307806e40428e4c08923914b7648a805f164d4b4610282f911ce0b0a241c6cf09ca120c0d252c78b5e1542916c327245a0c8a94dc1bd064535ae044820e889735ac22587c2a1b70b0c9c287132286436a936d26d064d49fe31586608da30c1c36686d0a4e313fc54b526d84b20c8a4efc9df2119363619981a505463632930c6cd060d47e638991f89a17342c3905251a3fe343493480b10321493696686aca1f31cfc87c81a4a45b0a2418352278dee158490cc59d0bb9483e8a286af0cf207ca903d437081143962d590e4a3f316bc47351e38da649c28e9c5d90ba2239a8e8c62b23f1473e2a685430bb9471e48082c911a9345600b8d14a2a30644888c2b1034943fe014838aa1f321ac1c4867b22854396180820aa1c718b422850db860e0c8a868c3c10f69432676b86951db542ce68286d492a31d144a850a98e8a4512851c029071141ce53d81ea9abf1bb46af506da5fa1132822c5cd0e7e3f362e986eb1eef239c0d24f63863e09946c04ef385be3dcc3574ef1809e07c2748d4610645358e19b81a50d06358a6f6c2c105860a241764dc389362c24a1e8b289b8351446ae8f7305c9347668e8f0e9b6f1cf429d4db38bf2086c45383370e864b340d24da9859a2bd26d3c491271d2cde5298b19134a2d749bb8b369b430eb40f84d9f834a0eb447381f09b3b0abc0d24d9583860bac6c8c2ad03211e6684287989b1f167c6c6c6cd0aa1361e8d4867f0aa1360e27691109afb13049be84b882bf057c4cd849f188135ce1bd857c82bf12a40af4d6d836a491a6b4c5631df925ae2fc821b114e0cdc2e98ca492ab255427484ed12d523760da88dc9acb35343d946d18da215426b1c33710d643124acc41712b104e609c8df3026e3962689c9ff1a2527864f08dc5026e37526afc6f50349356e4f08dcc97fb3ab43498eb096e32dc41688bfc9967119c34a9018952f32cc2828a96954713f45514d5990d60e1a6abcf0b1fba11847e648e78d0219f42a8452f8a5e239a6a7c6cf1a7f054c2714d3982e610d24abd0bd12ad348e39e821b114e1a8438e8d4c8b5316a40d249578842255a68ec27b1f3104be0c891a9025d346e35086a70349345600e812e981f25f46074d11899205cc0b78cb89a1b0bfc044863a9a170bfc0c84d038dd61bcc0d24d018d461aac0d24cfb98220642548c413152133de01c935099eb42cc2f1484f9a2a213a679c7431ee633c696686ae99db1c4c8f74ce78d0a1672671c579288d338665285dc827304e40998f2c99bf38240998ef099af075c38c851d056a16742a84cd3a8961452668c1f1029241040c848058e261c243574061885a20143f7906900c21e82663c39721e5330630392c0997b4ff42164cbb8502494265cc12f0321202606c92268f9320243e44ca5a59a0bda64ec62b0aa1326e01d856f258d325e35b86b30ac24b32499c149032123ce023930891cb159494d48d991ca23cc46c810311a523ce07d810111e52396472893301f223da64ac5590aba3b8a4eac9d5252d324e0ca819b01dd2fce85a86fc923b2fcc48e492d864e24b414e44af895e2b82645c3d51903054c2704c7b8d9e13725e1cbc324ed30f6016877d0ee6438a616c4df21bd3046072812e981f49dc14e41cd9a460732605cc3d059a30425f9d36108322e4a347c55f0d1d2fc65f88be2910f00bc443876a97bb168c990476b805e2f720d1c21903451d4e94b87530ed52966282841314b12fc691789d092cf4294673896697cb14741374bb5976a104c5da842517e12f865f08ebd04263dda5f0c21504323a422f8c72d0be11f1e2d483d489b7136c3e34779920e106458e41098d9e138a02ec0d902c600b402e877902112f0e8b690c89783054c1e2808e977b1d143584bb784f60a047c94bb597ce105c5f24b7d82aa05440114b77884e4e325b8c2cd05b2302a10ec5ed04392d0e0de84c6966300cc0ed82951452008c0ae807b013d2a5689e8230950f088c30e4a7b80a6013c0c84a358aae4112515c9852225049e2458127022928a60198216942317dc3da84072665280e079847492db02240c849518cf24c52477c6bd23c523b61e883cf0b521382447c56125d6067431186250fe61772440c677096a1ad2400c683025a20045f08023245a05540c848758aba073a02acb3b09da2d02014c02900a921c601491ce90d700a443a47ff8052524a3f9c02927f51ede01494548f2f00a4983459d805216721f0c02907c11dfe0148d3e8e4b00a48e9472180524b4238ec02928611c5e0148a288e1f00a4616470780524b72317c029190118b6014862e8c5700a46b94609805235f229dc02926fd) (q (ReplayFast.packedGroup 6 0x3872405c237000a18545e68061296216147c586070ab2084c68f8f408edb1db41ee82131ef11db61098f41197a3de22c2c237000a18542f98061296200d45e685f50e3608e430380c5038e18749c4807b1cde15b440586871d4a479c1d38dc10d5a3bcc2b28361064e0f5c0ae85851d1632f476445858ab200bc2c2876d013d202e11b80050c2a0184a58880b046e001430a861d0e460184a5882390c0e3ff2405c2370be64dbc30e81c70bea1c6c11c8893101627aa449c035179a17d438d8607018a52f49f6887926b2224c1328351224939be7af8ee29c3b3a2c68fd2c11096411c2b8829f2929018611b80050c2a033406785f50be61c8c11c806117c2071c9c480890322347c8f383a71b8204b410c81571d6d347e06680050c2a1c8c067806117c208dc2f985f50e3608e473782191d52202e990935910f1018611b80050c2a2f342f9871b0472181c03086871cce347c405911d043239fc14b82951d95202e01a8687046e2f3406680cf0bea17cc391871b0472181c06281c70c3a4e2400e808923ce06441d3935d1b823dcc2b282a9022a0d841eb8219192a52dc2b6858510a2202c21683f71ce23a8413d852480c308dc0028615179a1c6c6cd82390c0e52bc0308e1d05da0a5414b911d04323b2e10a8e691d3640fc8d193d09c3b00d470e4061819a033c391871b018a18749c4806101120bb410c819105d60aa414b82951d953cde5358d4b02ad3a6638d8e67006a22c46a686ad00ea0b9491d80490a8231ba73fc2150aba086474c8e7f0ada161442590470ae20a7c1724ea58e3600d40e393891a9a005c03a83a70d59399e35792490d69391e9d0910e9c3b3dc443c898511260e9c9864d1f871a085410c920d295523862ac87ca8eab07d43aa47cb805643ca3e4c02b19351d5658e8ac3161242ec59440058e861cfc11c82370c0e0314a578d1f11c20014a568ca10e2203143e48ff31c7615649648f6705d63e7414f82ed086609d47fb8ea50ea91f2606287c91dc650c46ed47c98c3a031494d82eb054e0a7c17682750f964aa48008fad07ba0fdc14a8297085a3cdc3e4902a8f9709d4723927b1c3a0a5414b83f71be61f2c73347c98f92435a94dcdfb28623d7e8008f5f07ba32f26fdd27b1bf500164708d1f046e08e439f8743295e181c062800525353a7e14a82ec800b3284a5780050e22031410c8dcf1ece00ac74f82eb053e0bb421982751d7e4ee4752c00920ed0016a5782eb0e2200123e5c7cb21ad001610c829f018a0bb413a8005007a4ee2002c2ed0c3a32846ec8dd108663d9c14a80051bba372c9d98dc491c3347c11b82390e161c4439f8743295e181c0628ea511c252b67c58be1293350c40c347fd87ba1ff2470c0c52932328447054999f7a38b47ef94318ab24b248794ea59a3e08dc11c870b0e221cfc3a194af0c0e0314752929b97c23e3e0c38219192a3e3a839c0e11fdb0a3c08a4f8f842a00aca5a4ea59942031430e8ea511c323847b3c2f925361c82752d44704323aac7548eb1192a00148794d1f846e08e43a194af006a530c68f8fed0c3a3e2ca6383a7292a0bb4535829f01ef10cc14a82891ece084c7738e7b01ee3a927b3cf671f1e03dc77a4fed9a3e530c11b82390e221d0ca57860729823ff417594ad074e52647f64ffd819a033c06282eb295a0e9c6a583a71a160ab49e58ffd13b232f47ae4d1fa98600d406680cf046e08e438887431a3e41cc5f08fbd10f252fc68583a7025a4f2c7f65073a98600d411b82391b361c2c3a194af0c0e41cc7b88879269e50c41d38d4b299550c63a1870b04725282839c0cd019e1c440628d0b032650c41d39073025a532e9e58ffd1faa0fdca64c999167e0b64586507390f241cc4f594bca8631c4401a9430a987033406787430e22366c11c82370c0e530ca60861d299239be01a82ed1a160a54144829700920bac03a829f074e086475d8e6f1d3e3afc07b8eb6a98308dc3a18035295e5302a64c0c50c0e08dc11c87110e86366ca5780cf019a530c10c803505da0a5414482971d96342ca60d4c7074e5304a4a54c78e861c2c11c88b1292a52866d794a0a98b2df41914ecb806a01241758075053e0ab409683a7298a0f6c4ec8ea11d963b1c07b8e70a98b4f2c7618cbd1d0d530e38594af1a3e01845f094c304323aa2a61c035019e21e410c94bf074e352c9e58eb69a3f00d430e8f7110f2347c1d394c1a93229aa68fc70b1b5e224a030c34b018a347c4f582191d563ac464a859307ee15b40304d1f90f200d4a6088931a3e4602a60c879074e352c10c94c127962762a60d3cb27da3b0c1f983f709ce443c58654bf8e2250c2a5ecfc7197a3d4aa5dc55521e552e629e85470cb542ee78d90bb067d52de7448cbd1d8d52d68798e98a95f52bc5f0838f1f16085410c94aaa95f52bca598e639cc63fcc1ce8e3a9cc70e3c1c88e62a9670864a598dd9071e373aa59c39d07223aeaa58d4af1f160e3c5f054af871a52b68f3820d0a7e449aa55cbe1071e3a62a54d3c905d91ff61fb842d0ffa35026fdcdfb1c7632f472354a79182129c45c54a587b632f2a51d04105d532f614583f71979020e2cd8082a57b0c9c191828923c5020e04183f7257a0a2aa50d1e7293f41046f6549d859a22aaa4dc40d116d52666a593caa92f0cd42a888e70a3a4d62a4ac2392927) (ReplayFast.packedGroup 6 0x124423e8a0b20862cdc9d587c90a0e355a5edc2eb19d641ec7378693188a2f6a241ce0d25aa158c98a81a50d0a178c2d08d3d034a1714241847d2745120e1d484830a2537ee8bf80048ffb08e43fe8d7f918222bc45a8dfb11364ddc81b88a08ffb0014375812f05d608dc30886f718ce181c06287fd071a39c438c8ccd1aee35fc015855f193539c609780050dd60bac11b86110e7e1ff42e985cd0dee319c30380c50fe6361c9e584bb1cdf0e341d48e271fae3f4c81e85570056326c7a647fd85d627ec3fe899516362c2459393d726ee40dc52147fd800a174c39f8c6727ce12fc1ae938f194242e400785d30b9a43e43838e630aa104be0028613046e1ff491c91810a7a0eb498a83ed025d33ae7b782131d6104be11b87fd230214f400292390c260eb498a81c5009607ac06680cf0c2208e409780351a3d1ff60028e1d07da1ff245dc8e7292e36341768323052a410a3fec0051c3a17542e780cd019e184c3088239046e016409780350ffa22ec473949e8ffb303c11c805918ce1ff4457889b28de529c8ac4c0f806a4eb23fec0051c3a175491d8c6704720bac0028e1d046e184430980cf019a04bc8ff8607018a303c675838d27961ff2675c005047218443098e1d046e033c066812f05d6303c6338ceb09363edc71dc38f1fa533ae633823905d6001411b86110c26033c0668e1d025e47fc30380c5181e126c3fecfc11f6e1ff47b54c0f8baa175c71d800f1cc6519433d8d8d090e33ac607831e9cc719fc2be4e3b8bca4cec995867b28c904be00285d50b9e175c0088017003a007c58592692392439492881a511ce04bc68a867f28c938760028ac3178f01b45e34dfba93622d23fec7fd1d5935ce2a8867f1ae5371e7bf82131da922ee0e488af18de2d7c44d946f1182520c45d4d1f866a1f2c011904116620642637c8af11360b644604c45881a2cfa5e6c74f05392cc60a4815106452c2e047814902aa0c8a561c0051017158c93947cb866a184c30885cd1f991f26a1d8b0a8e470ccc0c842218d5a0a5c6ae40f78e221c8c30a40618ab2326a002c00500c21d0c86a861501ee01843a1861521aa1a1c1108237000a23a430380c519421f247c58187073a14ac42887670f9600eca3e47cb8056018a3e4c5f3038e4e2400b93951a0e12d45e689c681ef17d42f98743046e23a411c80cf009a31149ca806d074a22044e380f70a863e0c3aac29719d103de3918f7310023702030c2210b6e08dc00288e90472018417582ed053e1d543e4876d1f1603dc53583a5097d1f2611c806105d616dc11b800511d2202c3b6cca11bd91d5611c806105da16dc11b800511d24f222f7c559278101862db8237000a23a42f78985058232840308755074a4c323aac4bf22a101862db8237000a23a42f782c100c232822f7c221046e001447482390c0e0314a498c671ea63acc7ef8559005e202c3e4839d193516de38585ee844308dc00288e90eaa1c6c2f3870d0e2a1c8c2f985f50bee2cc43e585b7223a1554110876d074229ac6ae86ad0aca0a5c6748f8302ad1db6650871b0ed908861ce85c51942001411c82370c0e03146ac8b0915862c7400780190a4202bc1108c9b022240ba3e5cb3119421d542fb85f30e1a1c6c0028237038e4e2400b8d07272a1f2c25a86ad179b159495a47cb966208dc3aa85f7000a4e2400b8d0726de328438d88e904721f2c1758c67074231ba598c755000a0e8c62247558c2a1c2c3a18b3119421d543b6c237000a23a411c8ded29251d565988ca10c2a1d0c39f87110e1608dc00288e904722f3411b8239000a1854385873f0e861db4598861d16ca1d541d08ca111d20b046338c6f998618e25e6cf6727a92cc63b68615000a202c1d18035298d224e191832704b20c1a405c00500c30e8c030476d8eda202c2db839d2239202e650838d0c2a1d0c38887090e1608dc00288e9047218745b293110f96319c17593c50a3e18e23e5c2c128720b0a3e4c23918ce0baca23476d871a00140268525806a01d2030c005046e18745b291070a8a4832002c0610a4a398c0028615046e181c062876d1fe63af471d8be1004e15649c48c9b002e4f947ab476d80c2149473180050c2a08dc30380c50eda4f9400b9389030e50c47c5476d9cc61db4a4c8e630eda1874a188dfa8edb3e2c30e8e6e8a4b01840028615046e181c06294b30a4a2f849c4801727ca1db42aa82191d061f246e7476d84323aea292c607046e08e4002861500c252cc2e28ca10e461c540628525144e4f9400780170a424e240c3911d1d220c1c12c9049205e52ea292c607046e0184a5980c50a4a18747c74525843232543b68525294a1f2c6e8476da96e16161ed8ec68a4b1f2c6e34061800a18542f98723046e181c06280cf019a2f3403094b10a4a3fcc75e8f5717c215bc2ac802f038e18749c485891fca005c428885326420f743b987ad1f3a1fec13d82771e2a2cc47de4525846e001430a85f300c252c45e685f50e36366c11c86070b0a3e2c2b6880b0d0e399c3b6889304ea0a542928e7a8edb1c6c7338035019e1c8c062876d112600e414b86ad074e479c03a8d0f086a053c95e48938e36399c06680cf0e2a33a4449831f1ec636041548c6e91271c6c7338ce9019a033c74c83a71e6d202e03085851f1608dc002861529622f34303880b192a))) (q (ReplayFast.packedGroup 6 0x124496685f114ce22242eb84b90f020c9c191829119e60ccc8f187c10fe61ae433887d28be300140d385d71186001409781a70bae173c0578a2309222224a3b8a670e8608dc2ea92cd19e218dc3c0832706460a44679833323c61fcc35c88bd12f617c4338d10f22c246443e845f18ce217c24bdcca1288519c63389059163122f61bb8d9a8fa316c439d86df1a7a32bc27f8aa08f031d0c00285d50b9e33c496685d7217218443f98a610c560a6c1878ccc815f069c00285d7118602ba218cb19065b1cb488c40af825e069c4448743046e02bc19686a3000a18442ea85d709721e04193831f05ca42246c6853b1942151c5ed82c311d2123c88284308f0304bc0d388890e8602bc19684b90d4612440028611058a17542eb8781064642246c687c10fa21f4e60c8b088fa31f449d5913524162a4453f47d18ef611d23e6c4ef196232ba3e0c3811b351e0614a843187e22cc2196c0050baa173c2eb88bd0e8649349f98549003622c41c493ef1c6902be09781a711120b143a18237000a17542e785d70b62184446192cd015e0c9c18f82e524b628548448d8d0a76328454f854717b60b0c4e3924d089a075c24883f1166203c419684310f8206d43c0813d023e313c9238bde8f031e043c287bd106a4c0461f869d179d1f064f789ed13ea33244e244319882266c62492b318850cb6196843103660cec3f387e90f0a20e409e811f2416355465b443183760cec3f4883908ea4c042748a30865b0cb41ecc1b306761f9c3f187850f7a440c5bc432d943a443a057c005034e175c09788c30c221d0c11b85d50b9e0a5c92680af24d2439468040af825e0a5c4e382df052a001430882c511121d0c0d382370baa173c2eb92cd249a12441f88b3106464af49c883331b1a340435c83ed07422d94a2781d707b217c44eb89bf065a19c408e8431186e312c53780af0f9910c615287d50fa6208c3e084310d3a30e2338c9ef13da27d47f0897a8be34e446008a6d188230d44cd8c491796310c08e8671028a17c21ecc33b0fd220e423a877b0e761f446aa912107b11f463f187bd0fce1f445bc82a5181a1a745e44b7997a21a746484b318b8a410a444c005034e17542e7812f0e8622245988c53259a399a598c12f034e222400285d70b9e0e9c5114a67846e00142ea85cf038e49a487292cd0fe52986461888f19e1288e4618c969113069c00285d5247622224ebc9d7180e4dd453349bf979e29849ba89be943b28742768a22958704748ac48c3915e22e4461920b1135222600281a7025e00d480883f107da0b142ea85cf0bae22f43a189c70d5a4934389867325fa222254fc297111d22f614b9243111d222645788c327de22f42768474834f001444485630bc616845b2812f0e8638743089315217206948bf86770b8a158c2f185a1262a4b5454983a90922282c1b080132662144c8218483034d2a4e69d8cd494ef171485c90cb21fd29d68608b50945f022c4f9cb310045272e4e58cfa9177076c088489d886a32e2444c0050dd6174c2e6812f0e86227430890b9034a19dc96688b5111240dca4d489d800a04bc375889d063622ec00285d30b9a1bdc097874305ca516c67884911c8e22ba45dc3350cf21fca44ec0050ba604bc2e686f70e862b0c4e38889074e4932444c8b5115e22849f78503221d1ff627f84fd14a51b8e5498b788907120c52284fb1491120e27f938685571714014412f825e120c15587fd04720bb414a82c5000a17542e785d7066a16c41f683f10c2232842e28b65208608dc3099391064645b444e88e7117606946f686b903ae15ec6228a77153e27cc39986e314e2329a371c6e3111220e451749f3988e27cc9ba8a74953f16c419d91950e5e1f9443686df09da2a7c31e93aa953f49c454f4a77a7222f4c53b8c4918ae4d944fa4bd386761f8c3de84751a7a327c34e8bd29a7b13a42778a98988b12441d48da6913b1ff417680050bae22746224ccda1660c8a622c1c5038e0bb414a8ca10b8a22bc6f688c30e26443c276922d1a0a22f23fec0050baa173c2eb833504722c744738ca10ffa356c3f98bdb85fa437c191831f051e341258ec1c503922f6a3fec5511942356c534867f84ca0c7a283cb5d134a2c645a58b5105b23542155c48304721ff42418335000a158c98a812f0cfe1fcc3418237055623a4a2042ab800a158c2f185a116ca35a469e8335262a1fcc3418681047231141c58b1d0556141a622c005066a158c98a87f30d06510233fc0050ac64c542418335025e0d7400787f30d021a0c25f849b071238d46cd867e8a0f0cd400281290a0d2c760028e0d046e23a44c28b1d07162854193832304b22f6e65082ba963b0cd409485c50576148493647fd800a35fc3e5467f963a103458d45078b8a148486d4483800a120c2eb85d50c22184c09790b90a0e2cdc2e28ca104720bac11b8c670c0e03146618e6f074212ec3838bdb28ca398c33f81eb075a123c00c85210ffa114a5edc89b1156230c460866d11712cde315865a8a0f120c09780050472175c63384c105d627ec9f385068ffb1b4c191450796122654594920b163d120e11c812f05d600143fe86130c22319c30380c51bf60e342b185e30b422d94241871924b633346bb803b04ea4ef2241c563262a06942418e0d25aa1a142b18d6905d603142e2865b17b6) (q (ReplayFast.packedGroup 6 0x149c1919391066642243f986b90ce22e3c5c28a7117ed149e1878ccd21720692290c4910cd22ab49e1910e893348dc1d2857c88af17cc2fa8f730f650eb63a1800511461acc6ae86b7287e193c30a8675280251945b28a93280907b60eb81ed05471c641d640f78546124422b80f70e7e0b1400288a30472493c24c831d19d21b243e585270df9126611c80f70e7e001445180390a421264175452181ee00e4151873f000a228ca3d86150a42368c85c45218c22173437b8c32854708e407b873f000a228c15182ed05d6138e01c84998f961852151c00511460a8c67480390e7e45d42fd86150cea450a22bc0f704720c6c176845701ee0c6c674800511461f2c3548491058a08e45b0852724dd115e07b831b000a228c67482a38cf2291c2fd86e90ca644946db422190d6428a07bc221054613043b6823905460bac07b83270512088416282370ef6126411c800512ca27d42098a5d207629645d942a381ee08e4191876d04420b1400288a30e860a8c24886a308ae138c3e98abf196228da271cd9b0bee43541c085d51b19115e11c800511461db407b845705471d0c193829709c61ab42e785d5259903de07b8221058a001411c82a305da27ec400829511590a8e002823904421db407b81bd01a202c485c8ca10b8a148450a87430c12124435184b912420b7c18f82a3229226b459889c507aa00dc82949c58da6163c6a349ad863e1d0c28689ad1b160fc45b049ad85fa25146ac921c92cb2e7c4d68b7f24162e52304c74301ee42e465085c50a422854110896500ce341c30a8a9f0c11259607b90b9194217142908a15000a0884162823901460e1471a8b9f16fe4d7c5ca4921858a33a414a89648edb088407b876d000a2e8411c823716ca366c30e88e913dd1db63b682210e86001486a8ba08edb08848bf4669935e2eac5c0920b1745115e11084b881ef088400288a30472479c22b80f705da0bac14480351b5e528ca50922b270a51942db43d989ce0f6207bc4570442479c0678239046e1d0c01a80750eda185407b9389086a248495e86690a2e0fca490c14f02e219a41f9476d84423072334c61521aa343a271c743064e0a5c33444578442472a1ecc47510010aae26b851284430aac1ec8221058a001411c823705da0a5414484e308ae12445b08801115a0c8c23a84e70b8a1db41f944e384720884176829507b20b1400284570922138c40088ad8b8a2482271c4570742366c155823904420bb414483d9058a08e41918b61046e00142e283070c3a124428d84e314062e0c2068b808ef722b45af445784420aac1ec84568edb18741834457847208dc2db876d07510aae15583f107b242e42e7856304420b1400288a304720bb41758bbf10020a544738b310fe60c8c369845708e90aae2b185e30b422d9477e93151c1a184c30883d9044208e41758335034a1a0ca2082ab0715126600287f687b308841628005114608e411b8059019e0334035806d05d6303c1d382ed066a352c6cd82950fee0f642db8b6109320d4440089c506461dec4f985f51b2215f24f9c15513e51dee02c82c5230237b408d819308ea456491684e70ef618746a749c58292248682184e708e920065c689ab171e4c945c244998fee0b144eb89d90c3a28bc0c882c50326271491684e720850f6630886130ac6347c8888b0b04d30fb49744221858a001445182390e8620041ec86150b6e2d84110849104d20c9c67481bd124232841a894751ec644da227c1b3093109a6400874307b218542db8b6104421aa425a8491000a228c1628239046e0a54144892106a234d44b2832313ea139c134861d07e509a68f18269089d27d623a8a2313562e1407d8a5692cb2cc4293c4e70a4d2486293892125ad08863a18239046e4d7411085650cc618a41938d8b037a328484d43d990021d0c1628005114608e411b86110ac6287492d8327063e2a7c4e389f51b360ea424886a31a0236348449315289e0fc40eb8b3101e2288c7e5896507b22e12511c475170e26ac8268b8e943b158c30885b110020b1411c8237000a0a5414b89f50752124485c8d010d72439498a83f116624af49c8845708ea0cb45c749f58ac61d0c00288a304720e849ae924d0e261c7c2d185a116ca3354155c2ab0b8a06f491648018e860b1400288a3047208dc06780cd00d601b460783a713ea18542db80f716c217cc2fa822127ca51446e08327063e20042b286630c52131c6c080a306c2046c30e83f309ce11d44d58b67171e3f9c5c249f5914627d492d8a9f28b527d62b18743052e49342e7940493df0bac2e28ca1142a37b4389922c8edb23a43b682ea93af26bc5d2811f13ad27b6045802293af26bc8ac8b80938b271423a840d170527168878b8084bf097c13282e4937f2ca42828a4290770dec1be8d4e8f9b054c26f445788ae329c3e6883b1531115e274845680bb117c02e497b917a230e9118a48917b13a427e8b568863443c21848ab8326023c8204889a36a12ea3e8c30501d209ca3e0c5d30b9a184c9668cf10dce1fca3c0c5610cb517c619a90410046064407482c2834f158459b412f8cf21674779400584720012057ca43132a2ca49ab8ad2800b04bc0d380af14ce22242f88005163a226c45788ab116212c41668ac3073a33aa002c0af025e1d0c00281a70baa173c6788637192e) (ReplayFast.packedGroup 6 0x2b0c1188ce3148e18249164ce1a89e158c6704d3b8ac6501217bcc4905ed34d611d91630489347e002823c9a330aa417d81909a0f080c8204cff9abe182267dc1910436229c679860899ef19449ca4cf39a060ac415781911a1a08c2266c145099933c630985d5166d2e0e20c8b8282eb4314a2e417182ea05c40c84baf88262eba675c60b19792dbe0a984e491c7238c2158b6e8be319e42f84ccf8d9e1382666c657280933266d588e899730cd44b991ea996f1c6c8fc4acd95c22b34168898c996336b425d497592ea10646514ca7804625ce0728972993f41fc1d2921c992317d42be47118e3e1c4435a4c7f931e0b1c4c94c7b8de20d3a633cad305ae265262bcf0d04f63e5a627c5610b3a1b9c2ee4c4b969612a44d24c4983ca513a43bc6e90cc51c8e6b7854b2115136e26d887681d303a4072872304d9311e5708f3f15a5311668c8b1a988722040ab45a58b4a0f4a579c2c915e5310655e8c33a3aa2622612c73d0d5d306633185a9a53218aa2d2c5a50b51305647f842b15bd30367c684251665301e5a3842b12191f1e3e38d0f0a75285e72593670826285a600ca85281d1dc6234877093ab16544ea4bdf8842107c4894bdb96562ccc20d890884c331e41304931982a10ac20b893097a7477c4c44355a8a615641aa4bd195ae105c56f4841908249742ff947085ab0b545e882d926b52f469528b16979f36dc1724bcb80f22a6a5e4c6e915852f1629d8da09767419ca294ba1880e2a42471c8eb082e238a5cfd1e505c92e762d585a71a352e5629d82e4971f0f9c1ed8ec4971b48241e84b4396861872206c40d218d29be5378b14970b1cf46784b79866a3dda5b2cd171d8524864908b1896af0efc1c54b43a41241c2509c4a90926105c5094b3d8c162d6c58a8cb1149d2c768b6832295871c4c38486ac8c6b1c6c38a863515092a8623a8b8a953f266457582cd16192a662ac800280ab105c02a423782b201bc11b85508c831cf43204a8f8a82177219ec33d149d23ee547841911f52a4e5278b5b239a2c0a548d28f167a10ac9474a89950a102253fcb3308562422538c56307da49ca537c583162d1e560d480fb0a121e52536d0df0545299e009910094c3474c52ec0391a05296649184191759295e0cd93850fa102061a58080892f06cc24b479d8f3a4d0a470c39711c104fe2d0813e92d717344b540d5800a33da016c02d01a928c6a3f8158944f06bc85347d194465192318c6310fa1288e0028158943b134c1f5853f07a60074501c54108a526a62e985cd000a05642a842a383ae0a8a0bec28702f91a6e002823a836f06ac0db4497892e1a6a251c219135100fe251803e90fb06ec43e49f7a69e48824fac40711d127ce75683dd1f8122b60028159115927be5a58169149127160a191f0937b0afc9a790408577356c0e282ba9367151400b90ae935b2d2458782d913351e761d2879c935726cc5694979a69e4622358cd4d0d6125ce074819092cb354c4cd49338e861aba490cda9134922f63168c7a915b44949634759a42a1d6243bc0e707c11d663ac84fd09fe2a2240ec491199e27dc6308a9b14f11f4e6c381a48f9f26ac4de8cb112f11cd62fc8a268e030a7418882728c834b3492686e703490f3e04583ce8bf729ec85744e3864e2d0c18f44c7864e0c7c6c582a9098d03ae4a280eb08a504360de80cd00d601b4499410b8216043401144ab8e6a1cbc5e24239871e38f211bc04b289d04fe2b183ed0bc60d7436380111ac104be08f81b5095603ec380881c81fb26242548ab481ef136426a9052800b00140978aa704722ab407b8607018a26240d982d306761f9c3f187bd027e08dc55e87350966487c07e84e2846f001411c8aad025e2a9c4c482d303660cec3f187bd027e03dc3e78237023604748da8aa8846f2a9c16981b306761f9c3c287d3027904fe00282370bf62a9207ec73505a606cc19d87e710ee208409f8973243636fc94e932d01fa190487947d382022ad23e7c00509221db635b867701451a766b883268bf7075c474869d1b362aca271cab7130a2aa2097c5fb09c604bc07b8239046e001455e8abf0eda4f3427e8ab48edb124424e8c83156d138e00288a30e7e138a338c02f052519b6473857c8bf717eca3d812f000a2af45548989157e19b455a4669955a2af44c48ab71aa22ad22fdc5fb092208e40028ab1279a14042818abf063628da304c149298917ee09780f7000a08e42fd860918ce12649f38aae8bf709d42fd8237246e00143038c670932303c7db8e3b0a4d1826062838d155a2af455491610fce1e1443b89890e7612cc97687cf18fe4c722fdc237246e001411c8607071a21e45df85279fa63ab47a6855919fe14862b791a4893330945ce43ad955a26241668aa8825f001445180f70e86115c30a84990b6208e41d683350a7619e42ce812f100a43ac3128e0d0c6e0a6c2488ccd061e42249c88a5d17ee443c5c743ad800a228c07b874308ae185424c85b104720eb42fd84910c1219dc9be86570536193c29085cf2476149c1919391066642243f986b9156a22f4218460981ee0014451874308ae185424c83ad097217ee3a180051146115c30a86b3192e173ca0f4499a58619d48f743ad81ee0eb42488743000a228c22b86150b6208e411b85210b9e17549668cf119e618dc14d864f0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c01a856300de44f402582310b46083c18885e2879f15642b78534869f184c30882eb04ae05642ea85cf0d36239c5bc91f3069e0f36025803500dd0d3e118857d14ad0c86190901508b63ce2190c45908ce3c8a158c2930e860ac40338c0f1a6a0e9c69d42b180ce05641228743074e0d443cf85cf24990aa64ba841708562582149c24500cf303c1628005019a033c035806d098e0a4c03382ed05ca0ac41ec8321047a48241e78191055a0aa4118945d069e1c54948831f063a143c937434fa3c604341e68715281d0c861d38005019a033c035806d0526019c17682e5058a0ac41ec8679069e291c19043d9811a515c2f8434f9a320d3a190c0cd019e01b4392806b06420faca48434f95860436183945913d9019e149806d00d6033c06682c500ce0bac086812d193e0ac40c880e713d904361d384c70526019c9e5806d00d60b14086831117c629ac334410d800a08f410d88a705d60a5414480cf019a0b1426d830f29222f8c53583d880cf0a54149806d00d6033c0668005181e0b7c11e821b2412229c08684b50cee20a4033933b03260234670840d069e134ca48440d8cee00e439e86c303490d3e561922c821b001411e821b114e482416f829500da01ac06780cd0d8a0d3c187810d292214345f18d1508191b1610d88a720e20f3c67081911a2a0f421a7c3a7000a08f416f806d00d6033c06686c5062200e439e8be304622f241a746c58436229c90482df145e0c8c0c8889d1a2a039c1f5922f13a2103667083d4879f054c1e7429380da033400282c505260bb417282b1047a1b1420646f5896a352a362c67919b51036271831f1a0e22aa158c059038a0724457889b16be51bc9f791588527033460784c700da033c00282c505120a5414982eb056246b4187831b04361034453810d115607d4362810d023601b403580cf2922033420283a709ce001402c89d90dea14343c183d88d8b033406782eb081a4f2a158c29305d60a24066806d00d6033c002823d09b60e9c01c829305d60a240668c0f080a131c036806b000a0b1402c8d4b0d8a515c9e582b109ce0fcc88b8c2f102e0b0c08d91588563131c00280cd181e101414982eb1a964f2c4ec806b00da00e436286d7047a086c453829504ea033c06282c50e4e064415890411abe01ec76a81a320351c9e2028d4b27962764a2b823d0436229c1c691c9011216440118b6501ce2eca362c005047a086c45382eb019e03341628059115608c40c88ce319fe0fcc9ff8a6b13b2275a26dc21b114e34f419186090406528c0c8440d80d60014341812d193e2d7c3a4819127c2136a149c29504ea03346078405098e01b403580cf000a03141c682c50d0e10348d6830f0636086c453810d0292524408d86c508de12d433b90bf00f6023c0fa94570d5a1c9c02c888d09ce05741eb850d13620a4c3c1c47513c6314460d89f1230a1e0c63849e3882e30fc4f48c210b7606d419649b1936240b44f184171861278e61a84a913d126c63f2886d0fc61f644d889e3095228b48c289e493c732ac8c28c229363105c50984a91362286c91989e29427307c5d6923319311b16036840d052a01ac0678005235a086c4539491021a0c6c18782df019a303c26382c51a2a4dac07386c528ae089c8f98d011dd6144c06780cd021a4dac073806d00d610141c683d72922139c00280c514262d9423a8d4f1542105c5c58c4d04324022550cc3718722ffc40f8c169427287c50993ba8d8b086c45386c529211bd66178817165e4562362c4e7080a0e9c0ab8a6b154211d48bd440d80da001460786f5038e08f420684b50cee4cec1018a470645103637a8005047a089c16f80cd181e1014263806d00d6033c1628d17081a064444e8d1501ce47cc2728d010d8a276420f8a1e8d8b1b1493786e3165e406459e901a8d8b139c63b440d847a089c0e382c5239218243628d0124de139c63b89d9102e107c2064c77985e205c23a849f190a105c63b4d17880a0fcc2738d16976711d45d98d4fa7ba48f268bc15710b611d4a258a41269a2c525d9d17720463cb423090088deb033403682c500b22ecc08d8193011e1bd42f288af1136456425488b88deb2ecc0c982df019a131c03580cf113a00840738d170dea0e9c561926f24591bd6002851b0dea00e4376823d178a08c268bc3f3074e0d44a288ac30b5e1394926873d0a2d33ae25a80669767033c066819100da01ac5d981c519c6182466dc3a7148d2ece1d38005019a514466d4b659db23b5c5d98ec285270a4c2ae81a316ca3b5c5d9ceb719d63a1a149c2931d7a3a2c7718bb30f5d0a4e0178d17052633ce2af902a89a7134c1f583cc99c3151487e945c898f01b403580cf000a303c679823d0436229c26394570b46089c6a78ce105d93546180831e9a9f001411e821b114e353a263ccf3000a08f410d88a7021a01ac0368005047a086c4538149019e03346a882e5024a0ab41188715098e04549354d518436229c036806b019e00146a7c2950636524467dc3f10bc133ce03680cf019a0014607823d0436229c67d94570b46089c6708d0d0322086c45382eb294633cc101832299f70e9c67d4d3d8436229c1918609060e064438a82ad046133ee002823d0436229c036806b019e033469e82eb05da34ec2b183ed01aa22ac67d4d3d800a08f410d88a728a2) (ReplayFast.packedGroup 6 0x1e437c8a9a8ecf16ec244c1b50c6e2fdc27e8ad885271a1c1c68fd31c4e2a2c3b3856d1e9a3edc149903c86d304ac35990eb1aba12241b48db70f360c6403c8787133625dc27f81030df23ca23c3c6f914590da6244812b0d661e843c389a1132626942dd910f1b06139c282899f06d250a44bb478785a62c5458c85bb0f0d1e8635987111aba1d143158368891304ac359871121d63574244873d232636dc33a84af0476086c4538d4d0476091405a86f71faa08547b5820524220c72257c31900f23c245db830d0f2d1226244823b048a02d4252d211064d122635984850e2235743a2862b0cc504ae25780fd015e04aca3b8156825702bc35984a50c6e12243d088291342264c4d2812b067d20a616987d589522c3a252c73d1885122635986370faa12943ea923509521acc31b80af091220a442885bb1695214633b86b31c5a04d478788e522a60d4c09348298d66205e26992ea8fab02bc3d0c74518851e6e9cd8c7e8f0f35b458747279f4e1e1c66e45cb844e4e22257c98d09522b62252c9a1132609344d2448982be093453a43ff957e4d7c55a4293a1d6357467c86791b6e08ec35b822304520a4c12242a5950a51c2149cd8b0566138a126d0e902571f94436852320bd02be09580af0b95072e2128aba825704ac569824d102e2b4a095c12b13f6072c149882912c20a940028974854b04ac149882913f6072c15289a31342160c4f142a5852604ac3cd8828852704ac25781cb825627ec0e58ad327ce093439341cb825627ec0e587d527cd072e4fd863710522c9c4ca84850e6606d41ff8b2123f61222095c1cb0256205c126c00513d904ae09581cb049a109442889a0849b43ac6ae82c9049a00143a1853b084e2402126c24d13e2295a126c2d30525072e4d5812b894a4f9c2528485014a1a1c09584e711622b4c4598995039606d423a8b090e8a1acc6ae8fd3054a33e435a94530ade2b9c966884b0b2209343d045cb893231044f28e26825702bc09585cb0e4e00144f680af0b9604ac3eac7270faa214600289b08fab001416b842712291e1e17c8a6a8e4f1e6c51745cb825602bc4fd93e6825702bc41489d7015e27ec0958fd0891342345db85cb15cd0ffe4ca81b5164e1ccc56984850c6e21f48558b0925022edc18c887a82572b4c593848509122c8409586f10cbd04ae0528661163e151c31186270c5613a4095848709160ffc5408b22891326540da8733268a2c7a1cdd07f207a121c2448579251102be1cd8a470d0e275c6ae90eb0e2202bc30380050e861adc0ac853b0e4e12147138fd3259a2b4c459899515ce15642958591036a212c152895f0ade086c3d0823b049b09347c98c870f2e3c2418592808e4f1adc33b9436815f0e6c523868713ae1c9c7138fd3132a2c940da8767054a1d1439e93c7048a285405742a59e9a2b4c38890eb1aba1ad429d867715ce2c8460482a5178a1f5400c878727262edc09e47678056514c01d88510ece10ac03147278e4e0e6e52393e7148e0e6c1cc8e2a85ef0cc417b4a479356291c4f68a47136243ac6ae82d314ae4e6c14987430a75295e67c8427238d291e52389ab93562b4c4ca82c919f22b9a523c005102e00144f88a2f884a2682516c2c91b6e4e6c5768319179628f24f8c2c905a600141498cf9084a2bc24ebc6b313ae12be4fd8e2713ca27c47ea84af000a286e9f389071427032475644af890a3f5c05284af050e41f478480e11d5a084c7b58d7917ba0be437982270c5d27c64fd8e27210e27965b18abd155e00149a08fd293af1acc41489e513ae27b621388fe93af27944eb497592ea26c24f2c82913f6001440b89e3000a1e6c4d185831341278e141902093af27ec4b08975132a26c621388d492eb0b5c96e49618506396a414cc67164d205e2128ade8f37109460146a78e8a1a9a3c1ce290dba38b2252c4a50e4f26542548b1e894b12c4252899a8d8b0b2457745ab8b561d1429d8aa713120b2455446c3816a4cca353c743048912be2578c471fa519a64b982708b572f4c5534535a0a2448a297ca850805143e215891481d704b40758c9e84874824121406780ce0bde19b823b9a3e08ea11ec67905ed03de5f1840680cf019c03b80cf113e479c6298035224e008c29f843501ee0bac6d78077000a08f40668c53294247248ce40f780ce01dc06791e718a6227c01a8023086a449c2b2853f1b5e001411e80cd01ee51448e4823081ef019c03b80cf23ce314c44f8035004610d402491270a820d6c60786a30a1e123c07b84528a1f019c25c44db89b2114a17bcbd705ed134e2a58a8e8527109458a4237942e03e43cd406780ce303c1498005047608dc21944c78bf200140ac85cf0fa2239c0f2857c87b3058c61e429380ce10cc149823c869f3cb413d8fa68527019c60785650d4e1a8410d88a705262e7411394570afa3272149c0670d521594122821b114e0334149945d04621c543008bd71b824d546918f73063d0a4e03386a10d4e303c2b282450436229c03581d727c2505c14982e505ee198a149c29700cd08de35080350aca01bc11b864f0c522e7a11bc06f0096299c89e815917ae346c11885ab046d019e03382ed05260e9ca2d42b1884214ba033c293069e16dc15882eb00ce095c0ac803500de41040258dec869f019c60782b1052608ec3088a6704ae)) (q (ReplayFast.packedGroup 6 0x261400281590f96158c2d18b7911ce04fc16084071a591b8e9e786e28a4309d418a852110a308d43a387cb061246643eac7d5042638241ce8f808fab4de476b47cb800a43545bb4521800a181c4838a4301263b5c74385211ba9030606082308dc7389c7a693e71fa615644af450791aa245416c890486ff2b9c1688b26827300fc13a824d10a204e443c8985047617e4002815907520d8c105823106fe4fb428387cb1ad1141e2db89d910260af21bfd1c1135a141c27e910f162e264c58881b51b7e46ec8d941398e8e00fc18a824d04ea21441c68005014a0ea409c86110ac60c5c1bf85e3262a168428d8b371216218c8ed86e286ff158c3088747062a0e340028159014a09d41a983f107da33c43ea886312f621ec2a3837f02a6137c88990f7053921ee0028159117a1f42431d01d203239547ad856f0d2a2a2a3eac5cf0e8e0c54002815906f61f4c3e887130a3a2f34225420b930a066c8628681058104e61268a6b000a181c01f8235062a0c24105861d034208243ea859113b2004400e811113c2128c09c4851871a181c7138f4d1fa614862ac8521140d20de1458fc09053088c11d8309041626cc104482587520dec81e8cd7211909361268cc28fab235420c899885630ac4506424d849a1adc33b81568f43122c9e547878446433a342c1a510d61a12393c01702b629ea388c1f10e0b003c9f846e591ce0af236ac23b048a02d411846b5a41208fa32ec2fd0da9190e515927684e725cc13940dfa5c6044406f84e4891308ec05a921087ff084c4f0433f93ea44fa126ccc3007e093491a86b30c6e19540ab8c4b0cee16ec35a874507fe266c4c984fd0dca0cfa1ffc4a928422592126c03f0d6618dc32a8157246a19dc35a8745189609343ea8992825723f45098e26815f10645d8403f891202bc01f8005025623544c689a303721ccc32e899b0c860ffc140846c87ff0b5427e84ff07fe4fea32ec4891c4e02bc01f8005142623520b3cbfd1d6902be0958167007e0014057865d05ae23fc382800505ae23fc56683a905aa1d1c0ac8351083208d456b85f706ee43542e794968cbb02bc0958167007e001448a865d0e0b10846dd465d800a24545708af307520b543a3815906a2106459f85f706ee43541f685cf080e525a0b3c0af025600fc24481671c4e3f4c2ac802b000a181c1c683a9142623fc64d865d1e9a0e6c2c78f090202243232ec363000a181c4878c9b1b7e3d3441288e90fd608d4878890482cf2b840028915075210642108b3f166a17dc1ba91c1169e2d2498c8b5c807f00fc4c4803f157604ac01f8c41015e059c7138fd31e262af455387a30fde197455b92551f6e0dd49b1465d836a1cc49a28ab482cf04ac5df803f8256122401f918d02ce197416a831915c228ec4c68ad9225e050c381c30d159d19764c6918d05aa4fec57085ab147606d4570830b159e1af49d28ad88b5716ec0da87330a0a428498d832d106e1a54382886282cf04ac01f836905aa122405285ab13461c0c18c865d0e220a040b347118e82320c3418985211a277c4e486c9045606920b3c97713460b544ce8079061a1be413b89911df6059c840899e8cbb0b5418c89770cba040c4cd465d85061972381d3fb0b7618fc381819f050209dc3938f2c8e07408c269870305023cba381c2771f52366417c8edb04263e122d5c12b007e0b5424482d70b560c643818a510f422d22381c2d506320a0c16b8a5101f2197603c8f2e8b570b5c9fd85bb1ada2d2201fc12b015e16ac11d865d15c2263456f8ad1007e2f448d88ada8cbb12242d58245047602d4095870313421c4432e4703825612242d58245047602d438187118e22086c4538485014a3ab410982191ed63f541138e6b23a6340a388c78710523c2464392110e2120a65db86290dee09b47ea82f923051e1e7eb907d050e3c248f482f91a551c0e0ee8fd710523f4a2d5c48902561c0c4c68787063228ec56c80fb0b551e1e56f8ae115c616ec7ea819f26523f5a381c70313461e1c18c8977061a26440a1929f13351e1e4d089a3134a16ec31f8fd5033e3f5a381c78716b2197418c8a4f26ca2d1a32ecb59036a12145ad934b0c7e1c0c5278fd709ce13b432e942916a51e1e428887b1fa61bdc3c3487b86323f5c14385aa90a31214756821304323dac6bc8fd49053067c3c3c60b1fa91c465db85ab80f23c22244c12b19850ffe18c897686d30da44d182cb131d0da616b8af2852749e4570412b815e0e343438d5d21d604ac14985ab1fa6389c78994330f4a3edc42694531e9a40f467c8db707fe2ab2149c12b0d66357434380af071a0a4c30380050d6e19cc33a86790ece0da456a898d11fe025c257924109122b8c18c807913c112262df8488895f3f4c713852b2346281a1b4c0af1aba0a4c35b86730cea1d9c33c800502561acc31b90eb06d21e6c8e384af0f0e0c644cd899700f225dc04b81031ce912be00291c7037212bc4d289970b7e14045fb44af85922bd457485bf264d0da635b86790ce6181c1c68fd31c4e15641b4823b0436257c8df8f4c86d31d0c3888d5d0d6612bc1b447678fa24fd21b4c4850cc50a4e09586b30c6e43ac6ae80af06d2263456f81b505261d9c56892411b6e14ec57185bb1b062fdc9938add09ce2b548ee8bd08ecf2634359876715c60c6456c8a3b0f43) (q (ReplayFast.packedGroup 6 0x250e0118a2f21a124fe49f8942951f363c9a948c3866a14748fa87b48ffb1ff44614a83952e13fc5514a2d945a107c8184a818e922cda130c261083e319253fc405080602fc9f24a7388f6444a4abc95717b524fe20b842b127d29b6639841718d1295e483842b1649291e2138425122528c65ef8a7e8c0b18140d24a2f81765232516cce520663172515c70d0af923d620b88f486cb0d944c04a1b8bda17ac5624a13885624ba302c2a30c09283604785e493eb40f40f78b78860b0644182866893e3410416149ed94da42ba4f2c62d21ed278e9b68dbe93c31d3c1e949df97f213b45fa49dd89d213f45fd49b38e1626ca4ebc14f09bd26e689582ea93671c4c38d87d2936309b494c879685c70b8c033471f8e261c6c38f87d281d303a413749aba41240f41bf499585ba019a4c7c86b0aa125d60ee8dbd15c125b69728b2c9213109c48449618d2e1a6477245b38b6634842a8464b8b7e192a4afc4ff08e90216042896c90eb171c84b887492a7097437249038dd21eda3e0c2f70f8123de0b8851a91df0ddc1c084b891a31cbca1741f583ea45ba22bc00502b2115c9fa48bd8b2a1db2459c475120922c64788917239a240a455c905258a245a3bccb770ef122960cd88aa90fb29441688a3c90f7032447e4863947207dc51f48518afa3632422c90d08322ce2412c1b9035e234a40ccb0102d11f5616389dc8f371ec42c0476d8aba4b2c0ea47619c5e0a1c6f2473386c2004c1f047278c5a1132337c28304ee387a1b4c3691599170e00783888a33157428c45818f3649022bfc5c303a1149e06181da8a27006439344af95762afc2dc8ab0812f12bc04d809711ed12be541809312a511ae2df89a4865f2c942dd8b28840f0a8c2fd41cfa4ca3ac20d3d3430a2504c617b81a682571d1c86a40ffa036086476a40fd83c608ea079c34521ca0692052c207046100fe01f80a501e603f409586b3287e18dc32a898915762ad455f8737036a13f407f8131155a0914062847506be507c236803707ae278409980fb1532395a098c6b30caa2afc31b8315146e23bc99b40ff8d662ad44c48655157e13f455d87370c6e1a1c13a81cf155a11d41d6838d036a2afc98088351032208427e8abb0e6e11b423580ff026604c42178e5720fe34cc55b856d0ad611e20e7c6b3156a06d432a8abf09fa18dc18a8a3701f611b2095c03f014a03cc07e812b22662af47138abb08563f4c2c0857f268209d40e7832f0f4a21349b1841f1fc6101c55883ed1fa904ae07980a5157a072c052898901e62aec39b803f095e46dc1848aab065604ac18b8233157e2a9464186bd0bda2adc3358845104236fc1b183a8895f0e3407980a5157603f401f82751c4e3f4c2c0812b018a08cc197d3c1259e3d344748fb6825702940798abb085623f207ec0a501f903ce052803f04ea03cc09586870e863574875853b095e0cbc1d644af800a181c7138b63071a12ba197c005007e04ac359865501e6181c0528275062a0c2445288fd146e2afc555866f144d04ae052800501e60cbc899812a865f0014052832f19522aba197c38d007e0c5411a80f3000a181c0528275131223f40da8abd154a28dc19780ab07520d8c4748527236e0c246418aab156e050c08f87611b7d1b8e86a83ff88322aca079c0a50eda03ca0e5c1cb155d093691289b8815f02bc49440f3977e029605280f3049a00fc37185630d66357432a85e123b235e41f88d2b05361ccc59891a107fe1f2ea388767882e26621ffc3ff19bd1b8e05280f3049a00fc35986550c7229ac414829105361ec4a2a898f134226942dd8f5d05423e9a2f7d2091521029612680a50bde1b8c1c6917f071a0fb4a458e348dc7093401f85ef105234ac07980a50dc6178418b9259083e4fb2371c24d007e17bc4148d2b014a158c079873301aa07141f694710b8a1b8c11d8879279e02d40f183530752023c01189df227d17be12680a50ac603cc01f82750e66031406a85ef0daa28c418b8315187617848ec83d707e251c42e287d502122344635885b14e6218a2f7c56304ea071c2d18d79062e1bac3798b7910f2389c7e98f4d27ce17ba399c245062e14868ec8ba1047d144e4c283831a5a15dc16040a581e6093401f827514d618e44148733014a496411d821b0a42144c21293ce8a2703141c68512814b1ccc1268a6b014a00fc11981c1061232843904733849a00fc53580f3047e09141848be317411b8e1198317062a23a41d48b25132a2c9c59485ab1485148680f8e591eba281c97b843e8a2708642ae8dd527823a1a1bfc6030181082e58d81398842241a079c00502b200fc09c87430d6e115c359943f259a03cca0f85cf0c2903ce126800502b204e435b803f287e4b3435986550cee19d433990eb08ae1d0c3b38361001e004c95c86152802168c6668cd5080e506c11d8513062a03cc6e3413f86fe265209cc005049a029401f8139105229ac3088613027e148410587d5279d082e126803f027220a453580a50c22184c09f85b1000a0c54184831710a2082a290ca1b1c4d082e4ca8907137e2c9c52181b516522be43998093230d04fe00281590752158c2bd903d11d220949b0913f04d2101a09cc607049a00fc09c85210476086c37193e710f226142fc8e35041608c409f870b05820af4696825901ed04fe2fc820b0462) (ReplayFast.packedGroup 6 0x3a9c668821303a21e8c3d29063109a07fc2988c330b15277e02582ff04463da45d08f9b06e601d41c6855904363a9c668821303a21e8c83181ff0a62277c34c83a71f510dce7cd80331d4e3c0414e821306e5281678987a30fde4b3c20d9302872f156450292a285ff281c1cb8e1f246e08ec17f895118822e847cd43979f5e23a47cf82ff1e264b3c3d280c5072d0bfe11d8ea71ace084c6608f6905fe0c041a18345040d281e5038cd797ca0a72503c2751d4e33447d78a071c3e460488d823b0a7a1514062800506120c5c2ee8cc11f620f9c3384a0784ea3ebc50380c519ad281e13a8faf140e1e941cbc84d072d335e9548cd699bb00bc2f083d701924a5a660c21904263ec48cc8f68872f3ebc2ac88e91f3e08fc1cb8cc099b719e46124cd791d23e7a4dbc2df136d333610d82231999334603f807d1f422a1c7b44ccd9aea3da2659c6fb19f532be7cd82750032003c6b382811e02415c0878d38995726d425187a50a624aba606cd0323b107862b787f90fde1d7c3d6884b03c2074c16594528fa71f4c6064ca9834a1edc8de885883b3261447481d8993b1244a1693ca99070bb46414c99a20a122a649c31105d9019601d8064990b27ec9cb4c8385aa4f2c25d84848aff15742bf45c386b20d6c29e85c2844311fc1104bf38a8a14fc8de8bf298ff2f5c12046fd900a1bf263cc1a7243931de0178d3703a131763a18c5c98e70d1c0c84095812a2e8a611c2131edd05360ca814d184531c6842922f23d931a6a02835898cf05148944c65800a01da62ec6af0c2a19cc33a87d098a70ef48ed8aa106a21b3a628c005139e2692626c737261d04f625981b51a1204f256ed1f315b91e6e3cd82d498731d34a2e8a20986f39a410a8e7a939f06d409d8785106a14a48d9873716b51f563ea89ce8d631cf49f185d10d612fae1a08f10899701dc01f41d1805e0742032c02b00c90eee2cc84cb25f6413c1dd427f84fe43ea077c19501dd2e4672680451bad14d627c9194895f14d42574b73987231345c848c7918e12ea5b6c41d084a2faa5b3d02f186e086479d4237800a08da053c0a72679269e5b68b6716e6482c4d34c37992a3b9c7728e8d186e3772626c41f173530e620e8c3898971bcc37585d10fa5312661d8563239e35e43684b8788ea2e1a621c573276d08e6621839d0471310e7fa83911cc930e62128ba6873f0e7c24c4c378c16326a1cfcb89073e061a61acbe117124c2c0c347998f323042618c1631dad042699a8c3b02110936002824c985f0c6411d4c239ad608c2610c6b32326198a606c86b071125664ac8a5097bf2f7c6064a439e063efc2308fb4867b0cf452140f781ee26aa60fcdad2119306e97c915716e5213e2aa860b109e40fa4f7c9ef15fa050c5244c17935608ea605ce5f1fe24aa48124c098aca503208ac4e50e2a04525ffc6f30dd6340c1158604833314f40cc4bfd845636725fdc71f091d137610d8be4865f0cbc557432589ba1bac1924b9989de2e620a8c31d05fe05440aa82fb26fe36e25fcc7130e12313a5facb89030e0e5c5f04be5868208ea5efc41d1f192f4e06880b504751dc62ad8770979b1c5436a4bcb8ac639aa5c4d11d1f152dee0e98c7d19e5237659184ef148506ee0dd88dc81df066c0778a2e8307085474d40cb8306032a5bacab909da2afa100c20112551e666a587988cdb174c2e6866d166d24fe49f842b247d207e5c38b751712207c5bd48dd83722372199c33317c92f2647684de976f0bdc90c498f85ee16744c74bb391fe106456b4bb188322d02087c16f021d2dae38d8b5f058604a45b5445588ea11525d6c2f70fa52e861a080669233246448d892b227224a216ec33105ba339a5b7c6bd06591a16316868493d31a0438e42cf859e27a24dec9bd0e262dba5cfc5f927c92e7633c892294571c2c51544a1a0fe12825c7d4b924fa504a5bbc2b3032104560d2857d0d9d037608a924b01b92d961188c9315292cf61bb8a8893bf15649cf858a93bb22948da45278e9e149c08845dba55a176c352869f0b3914064ee89de89d713ac2808cae966f0cd459b49bb9376302a130cc7904c1169e3008c48892f0f8c5c740bf85b2125a05cc0bf2389029605c80a4845f169c11748bf82b2001445f4b0b802e2c2a59cc1c519a1112e2a0844a966f1cfc9b04b2188d232ca58dc1c725a12c06285940a825f127c0974af9858a344a4acc4ef16a90ece1d9842b12b12bce8cc830d1af12bbe301837912852ba68b686c723c218ea573cfc31f723db40418f4e93770b644dd437986f21022493d313124d21f643e8976941b064c0cd8a0c91f7239c49148f591f610ac47a88fa953b2a7427f84e925252b8e73b8ee108c23b320e6c02f03992b762e581a481bb03742474ad5a11a12ea491c8a5057d03061d780c0812b0254491444d928a11342298b5f0452039a117c22f266528d634a8a349303151c33e9358818326046b086030182005c0f8471f8e161c7a568ceb91dba50cc6eb4acd9e3a0f7473e4ab392e609aa412c1b510492a8e862913f04612a861bb85ff0805284e06489548297052c0474935926a284c5f34a7f880e23a453f47b5950a1ed2516cce514592a6e794901d08c2401254cd07f093511b627e846c824f19ec0934a9782e605bc21a4409945e102249ac425084e24d2199c33304d5)))) (q (q (ReplayFast.packedGroup 6 0xc1c1d586b9061e04140d68b1716322c4c0528a40835b0b644f38b5d16aa29442dd8534820b264c4d2899f12ee16ec27c81ac814b1cc42dd84f921590216086887905aa01b4162825b00d631bc01182b7010a0e340528b5d020a2c1215bc38b047504164d18b1703660b1443c8985169e047c00292590e560b5413a80590d7a19943f387e30fca1e14410886d226616eca26923306520eb408288670bce17ac36a82b7167d041639581050bd215ac4a743ad969e268c08f861b0c324f2c23b4329a07211a49d840a580da0b14086887905aa096c0358c6f004602140528b19058a21e44c28b110cd60b540029259047644cc2dd8329071605ec57b438b8722080c12c871b0e2a4b4a194c0050bce17ac36a8b0d056f0234a38417b8d7a1cc44a788611106183c34a86de814b001408692590e6201b4162887905aa096c0358c6f004602144c282d9134a267433580a50daa02343e540a586521c6c2f382bd048e09644c886bd129e21243f187db22fa05ec17a4085821a0b540028039010a071c36a4085821a0b5443c82c5010a152c2a08952810b043416a8039000a1b5411d810d05aa00e403682c510f2096c03580231a8a033c06680a5010a1b9432c829d063622ea042c0cf00da0b14086887905aa096c03580231a8a021415b8039130a0e9c9e5838b075a06921c5c10d05aa00e403682c510f2096c0358023011a303c2be838b21690eb61628879130a023425d8c0f14561ffc1c5c3510ac627649f641559a2a2f0425a92fe821b1da411d82f7058a033c066806b00da169c9f083cb075a043438b8022821b169c3b4823b00d60bdc06793e107960eb40f2800528ae01b416280cd07160554059808f021a1b442b2880487971da4162873d047a2f146768580871700743b485a704760bdc16280cf00d60eb40f2867f074a1acc18f8f7307960e2c3ce812d110a364a33fc3ad0dea1da411d9209003a01b403580cf02ae19fc2f884e70ffa4adca48467f858a201a2f8c005221e195a2d3c76904760bdc036806b058a033c06687890e2e1ec42f88985047a22bc2d3825d0cfd22be11d806b074a33dc359839110a70a444e445a7858a169c403c3a70d65195e9458b148b4f1da411d806d00d6033c06687890be2169c3ff82c50f620bdc32b866907220e9c6ae47ff8aa22f5c052423d8cf230948c9864d0ca60e9411e47898ed20bdc16280cf019a01ac2c083ad23de10343ff867313950eb64b28005250a08ec49084fd075a264c20b910f153e46c40ab43ad8b02259449084fd000a4a141d685bb00b206d4254878915ca04744e78b6f01f62bdc1878a408fff0bdc06780cd00d601b400280390caa103436a86210046076c14e478989520b3489a8a3d24160c6c57a4769858a07140e4889b115e1ec4a4e4751a5e627249ac46d984ba2602310cd150109183635e872d09da447c8c245ef8c362fba2cfc059194113ce08f81a909e6319c07d87888b1743ac6ae8bc489bb158421687b6896f26cc243442d8b3e33d21c8c01d0022080c54a43738bde08fa165c8a5196e0b02000d27502661d44000419f8ac22e5c9a88d1b033d043e087823e83ff0e742ac805900e208fc06293c104ee043c5f2907a821f168c99980d1038208ea038c1ff1e8a3ebc2ac810f00e2387c015839d00763a9c06490ef268e326c3b182130432181c8238f691f6210fc2b1821b02332bcc1204071821e3ebc038838f00e63e7a038c1191d4e3ebc0ff8f450ade043c2ac82cb0b12212c42987ef0f5a00d43fd827517423e6c25b8f01195e163c0388fa307460e9c7cf87f11f510b2e7d786070c163ec41658fa105d316842b183ed0bbd0b2e7d7860b1f622e847cd82cb03fe09d4303810f02b2158c17486d904263da42d18d790dca2e141b442e983fe3d143d187ef0516498c7cf42cb97423e6c0ff8f451f5e15bc69986991f52048e2b1923a821f07fc7a28faf0ade156406283731f3e010c1c7810f02321fec3d187a50fde213475383710516162481f83f51f42103c7d883ed097a41c47b4410f821e04660178ea6821f09d408c8faf06e63e7c1c781ff1e8a010c06285591ace03340678ea717423e6c14081e11e020a2c0198a2903b6043c7d081771f560f949588f6928ce02343ff41199f5e0dcc7cf838f03fe3d1402180c50ade156470f82e90056018c9e08c9b26161d8c3b4860d208e214c8fb90d302460b2c08c43739f5e0dcc01a80371c3e0e741c843739f5e0dcc1ce8c0f1c3d0dce1b98c0f07233c0401880c503fe3d147d7856f0ab2387c01d806320ca1d8c7cd904709ba077a1b9c0c51f5e15640ff8f4506e6387c174802b1f52326c1d0860b20223ec21b9c1ff1e8a3ebc2b78559009a498c1d1853d0ac62eec1c38fb107ae0fd430585890c4210b2174c0c503fe3d147d7856f0ab2387c015803b00c64f043b1876904ea411c42991f70b16201c14f868705d23e6a17fc39120c907fe7d782ff04463da40ff82131d4d07fe17f82231ed20dcc70f89df007e156410d8f130f461e94831884d073a2abc7538cd103fe14c42c48a0507423e7a4efcea706e6387c2ac82ff04463da4115821b1ace334410981d10f461eac3d290630ee6213466681ff1f6214c41ce85890c0e281466e8f9f207a0abc68143738096156417f82231ed2086c5d08f9b06e601d41c689df04ea) (q (ReplayFast.packedGroup 6 0x21404d8233019e03340928319062a0c2c0c089510cf21c5c3a8418181360b140428745110204940ab831506160c641198331019e50f41d386b3111e29aa092c0eb058a026c0428745110201b40358233019e0334092831702ae0604273818509fe13bc56c88b9168a0b243638c8115da444ca0e418589ce0cc44508a3b14920b242748a3d149a25443638689190105ee0bd932f1475060616281b50e6e1d1444080590a5220d43c2818112a24c5c09d8a6302f60b2451d4181861a0cc432686e90df219a4a0e943d074e371a092c0eb058a026c0428745110201640928a7514a62d4408f87fd18a203ec5a541258ffa16ec07581b50e6e0b1404d80850e8a22041198059000a04940c08a4b1472047c24f814717ee273c51f8285061228ea0c0c0eb058a026c0428745110201640028873030205ec0c28491093e33e43628ada830b06d45fb89cf0c6e254498b418181d60b1404d80850e8a220402c80050612055c0c28afc824b16ec07581b50e6e0b1404d80850e8a22041198059000a0494109918703020c240ab89ef030b2bfc07d811f139d060607580850662033c066806d000a085c0bd8e7b196639da0bdc0f926d104960da8a4b10c6047c24f8309139e2fdc1428a3a81d70b1404d80850e8a22041198005131626844c48125131a03ac186830b134a25dc2dd81af0a0a0a0c0ab8bf681d70214119898b131200144d080eb024b00144d08317024a2692075c98d1312262c4c881f7050609dc0758319134a1af41798c05289903ae4c682771312262c4c881f712ee050c17887dd0f26480c4cd409b810a08cc19882c5019e0334035806d000a03ac0bd8317063231041b48217061a226c4c589a1131a25dc4c8814303ee06043df821d1e36075c4cc8cb90342091c4cb809b050239a20c0c7db04ee0bc20bdc0eb010a08cc002898b134626844c489a5024a0da40c0817b132106064d289a30466262c00289a1131204944c6863f0b76226c19880cf019a01ac0368b7d061606444bb812d133a06bc282849d17ed05ee2dd87310bda1af40bd41258b760c541848977132207dc6da40eb810a00140c282d7096603ac0868125062a0c2451f8b03155616ac5834125810a061416b80eb159e0c2c0c280051806021416b80eb021a4fec62084b30b5628ea086c3170e0503ae042818505ae03ac0868317063228ea086c0eb030a0b5c0428233000a049435e8729021a310460181811581043639486bd010a08cc002810d149e28dc51c81818b7617b40bdc1810d1a05ea092d3fb062a294a075c185028612cc8978005030a0b14042825d062e313417782330662033c066806b00da0adc5a582d9024a1a0c09689f7110a03aa16cc2d1000a467c2d58af0856f2d2c19586bd056e2aec5528ab70bda233a15bc6bd028616ac56490a10fbe463a12ec143030a0b5c8978ad8830b00140c2825d056e2b846268b49095244ec90142b784ba06140428005062e2d6455e8b5d0b761cac3ca8b4884bb06140428331019e0334035806d04ba2b841b488c1160a2df40c8811b025a0adc18693fa856f03e40d48059279604ec3c28835144d097604283091609091e0d08246824b007412d8125144a27dc38589ec848f008c4a183c1114a365a0c2c085030a2c141858a50830b02141198331019e0334035806d000a23045ac8acb157a294418c8b5d0e56051c2739491062a1c920a3c5ed0b760612086c3150109041612e8885089902964428944810b01b403580cd019e043404280a518de0b54002925910f2351416281051326051c4ce8683211a04b44fb8247032222140a08149133e25dc360916724020bd20a3c005021a496408289a3132601b403580cd019e02140528c6f10f23514237866b0476088c0f29133028e008c8208b39144a25dc4cf91670fd220e49e5914c828f264c4d1814712ee052c1d581ad134a16ec0bd85eb13320f248b9899f09ea4fb20d6c31b05a9051e00e89a30e62264c8b387e3028e266420383c915de267c27b93ec828f268c398832b0bd6103c42193ed0d822f044cf4105836a02140029457021a49640828b170e6201b403580cd019e02941958c6f10f206b408d9041025a2294588866b056e4fb45e083c116262c340a386c10bd64364423882307f636fa15bc10d000a107c92c41ad821a31bc035806d019e03346a2819102a60b5443c82c514d208ec0d6844d193d06b6036806b019a033c0868085014a04146378d450322054c58986c10292290402c8b11279613cc4d6410580da01ac06680cf021a0214052832b18de001492c8879058a0b6439c81050282064c0a9814916aa294436091670fce1f8c41087d905ea091c84682bf169e199c340811f108646042f58b3f24120d8c9e58478820b0b6403680cd019e04340428c6f000a496443c8d45058a064482082b9056604b4082913328ae16f44918b35078a4f2c5aa89ad09d2443a082c10d00da01ac042913310f2033c0668d45032204b415982b918de4104002925905b2029416a82c528ae248c0828b5d056e0c6c0d642b7a796443a0d6c959082e0f2459f4105800a496439c81b30cca1f9443687e70f0a21e406780cd1a8a0644096811b00b21af48ca944d065226b2052c0a5160a2bdc16c8990814b31bc16a800524b221e46a282c504b22df40c88311057244cca2b91e31246) (ReplayFast.packedGroup 6 0x182c2aa856d0ce200bc056825113a903d603e834b008600bc0d18753049e2752074cfbb1e8e182c2aa856f234a26d203dc0c500f61c647a88f3d1e9a182c0e394611e92023401181db01ce3ba47a5827b08b6259a03dc0c507fa35dc7b78fd3038e01ec13a872518ad01ee6bb81a3214a01ec3d180230fde039c3f88fce816700140628ead1d5203a475885550c163a046778cbd1d5603d496c8e8f038e023401181db016503d62b7885510ae1fbc42684390f5d02b62ca909525b1023e6078085019e0334035806d000a023c0a480ad07ae2f2c4f540ad811e029404280cf019a01ac03680c5071a041408f80cd019e05240568f511f763f7c1468fc4815b033406781491fd603140568fbd1ea63f1c1a5804300fe0a2c1fb87f90fde2664595802f0eea1eb4006884b0b1a0fcc04f87fb01ea514c273813c815b033406780ad0293072494a808d194d02b62aa802f043226d41fe80ad1f65047e0e48eb11d5233bc7598e810c1625cc65e8023011a3aaa082c3a7011e01b40e4806b019a033c04282f712e6008c044808d0b460294002838d0ac635e47359335128a12dc310829f11ce464c64e8fb71e9a3f042b8906b0515023e1c6806d00d60214052808f023e0e9c067810507e20fb4573814919863edc7b58f4d01063f020a4c1c90d6643ac6ae89dd190e34fca2794910d6225ea092c563019a00145008a891119047e1eb8104823700bc1aa4105978e023a075c3d7178d029e0028aba811f0294042806d000a0e3404783a71ee2029c074c3d707ce3ac4305904b0d66059c5ac40a787ae3f7c7598f531faa15640e887a5209621344ff9452811f01b403580cd019e0294074827503920bdc4b9802301d6064404783a70f31023e0428f71156202944c280cd00da072403580cf010a0bdc4b9802301d209d4075808f1ee20e9c1f587252922028c0538f0881d707249c5808b2576150416540e9818a02147b8806d039201ac06680cf020a25cc011807b071a03ac7f680e8820b33bc25e8d4881d73f7c3388eb281d303a40d18eb081d3182c3388ea901670e5c73640a581d601ac0679239038a0214066806d000a02cc39280a501d20414119834523020a8c29e85470af22cf40c290e5023622941828922823743947b887f7023628dc88484bb1fa23ab40b18f088237071418c830b2922135c4f6410580da033406792390e4a01ac9f081c5000a08eca2b81e5020a064c15982b90d3a52446af831f19061b42082c19102920542074c0b32472071406780cd00d601b40f5823301d206440a48b7d063903a604287870166001491c806b03d626ac0f881851ee2033c066854701d2029407581990af208cc036872527c207140c9869d2922357c3fb83a720fa269a052c0cd019e48e4059806b014a42343c381f10a7a151c08280e7038a0334035806d0046114c5e08360820b0e9c1cd40a5a472071406780cd00d601b44b98023014a07c42a380e8814b033c09680a5193d02ce0759239038a033c066806b00da047c11d80b306220c6c45d811b024a25cc0118155025a041464f415583e2151c1394125853a42343748c7a823703ac4148275010a03141d38c0f27963ab47e98f6b090a01f41098c6907ae19c2059c06d00d603ac08f93e1247200140598565150102ce06780cd247201b403580eb023e07143048191047620a413a93e1010a046c0f880b3208204b414e807b1176057406293cb09763ab47e98f6b0ab2521a08dc0cf019a48e4036806b01d6047c0e286090322046c414808500b2001429e8547167a30ec7b88801177e12ac8c5824c823f48e40e280cf019a08cc1a2831706120c5491b918113da22eca5c815316ee335a075c0eb246e19e411d87451ccd03ae11180cf0466049408f806d00d64f8491c81c5010a033400281810a7a15e40f28b3d030a3dc40758609134e06440aa86b3096a1dfc608829c82ab033c0669239046601b403581c527c206042bc80eb0c12064408d811f010a088c002853d024a2cf40c28f71134e15ec0f2805905220a6c1d390eb280a0c1c0aa8323217e5244682824d1772028c2739159103d03ae8f7919301d630920c2c5790a8a2ffc61d41818446033c1198125023e01b403593e12472071404280cd000a07c433c8717047a008c5858181181a3dc44d383a7287d06062a883c706c10496036806b019e4f8491c81c5019a151c2a58541230207c465282330446182405986d1063e193c403411f824a088c0678275023e01ac9f09239019a01b40c28bc503021cf42a38f6303e10616002806d00d60334067808504ea047c0928223247207143898709100a43ac3748c4f110212441d28725064e0c7c7b8920929220bf42738d1d18ae2e1c1268bb90c16113c5c54181838a2f1439e86091b1602cc074412584ea08ec08fc06b27c248e40eb82330e8a4604907858b282e14f4481866281d7240c979409b8cf2372418082f928390216162809b010a1d14440806d00d6033c066805901d6060409288a3156e028c39b811f000a2ad40c28317062a28dc3fe80fb139d061655a81b506622a9c080813b0e4a1e1441a85292242139ca488a36830303ac162809b010a1d144408059000a2d3408f849f036a2d1c0c0831706320c3456f8a4f02f62c0c27f813b22b643720c0cb5b09fa273c07d8101149e0c5456f4125858a))) (q (ReplayFast.packedGroup 6 0x210216cc00d1059087627e821c85a3013c9d342cb801a484215cc5a32291043e002810e856f1504547428d80222c2a145c33508990a169a7892284ef19f446142738aca49fa079c33101e509a62ea84c684bb005c5e042518a9e112a127c00f06f1092e2a883c31159091e017876c847b108420f892f000a2f9a10ec1b5095246ca10bcae3042e00ec22f8ed2842f11742348e7283ff11746f5410f9796043c0ff8d790de61bac2d191c9001a1b0c93481c723ce227c06785cb18962de444e41ff821e2e842d181ff17961764087800d24d21d34359821723ce227ca2b80cf0c76087417c830f0f363212087c1ff010a08ec0ff8bcb0b4602140879269038e089c01f85631af2340c53092cd05d5043e2d186c324d207fc042810f044e00fc17282ed0cf2340c2524237810a08ea10bc5a3001a08cc90641ff979607fc2ec8237042e089c2d181c7047a1c7c25d423d866e340a11bc1ff0e9a168c0e38237179617645c2423783fe085c11383370d46340a10ec1c7239210ec496421783fe4664186823a83ff158c6bc41fb8ac60ba415241478e56051a0fcc425175d07860028745244e1aba0cbc19714d9068e00281a283af001400681a3a78e068600284250acd067611b8bb4832f104c2128ca2830b158c134408985ee452411188270f0e08ec04482ad18e5060646f842b13f905460a88155880e2f920a9c59307b60e543ab90690852424a0a8c03f0bfe51c455080768297291c52b411f8ac21772086c3b309fa0aa203dd1411535018e6a0907500f500ee73e803b1bea018c78e8f39023e0e3c6078f1680c73ce403182e91e76182c1f38219021a3cd41f58ba6821b3ce4305803b1bea08641f28559006a26d41fe84a30f461e9c3d28f170a6214dc2ca880d2132213402683a30b123bdc2e38399038e0234797802301a6449c29e925d250e11bc793844509e2110201dcf39073a052c79d806300760ba478e403b9e72054478987ab0ee600ec0a58f3b1cfa0eac08641519e7200ec0a58f3b1cfa016403182131dee088c08740a180fe009c06480a1242d052e73e8f390293086478987a5109a0e74092413da3564272031c13d1e76018c6fa80051cfa086443d413d9cfa3ce40318df50c0e00ec06488e11e2e15ec09e4063800a018c03b413d9e72015c09e838d073a14946fa413d827a084ca038ef6827b15640e887ab0ee604341f6813c821b3c74566810d0ed603246fa413d8ac6071421685a105d2184c4fa41258ab2182c1f3906f0945010e2ac8042823f0eac031803500ea013447985391e2d043678e8063009629fc03a948b00223c5c4138e7d07ee3bdc1098b9280c70e8c1d38f2f001a3ce40318f110d661a641b98915021a08ec904811b88322cfa086cf2f0e8e148c20c84211e6a2cfc59a83f121a9010e02181e10515018e1628beb00cd00ee776803b073a15640158e7d159a03241f38c9b1e76181c174403b80560e74776856f0ab200ec02c8e7d0192326c9da934700c6181c77b8b670ec6168c82381df04364c840ff410584ee01c207ac6bb09da0cb2075c195031a05e2074c56100ae15ec1c4847f070e323c0e286a50b3a154431291a90c0623a2050d0690fde00f41fb80a106e103362f28bfa8167269457a82d116b902b6122823b0bf208c2052c403045e1012047c193032e342a042c341007d020e002865680db38bc13e8e10801b2e84006406b82a6114a006c08500da003403583a7181e3edc82a85231f7101ee0178213252d01ae04280a500d600347a88e8106c6031403d8f3d276a084c1eb88a3024901ee04280a500d63a04006802f1ea215b40478f43000a0e343a68f5504fa34cc34983a71e9901ae1b1800d011e021406780cd00d601b4002838d00f633bc05680831d560a2c3fc875f09a2086c8ff823b233202241868c48815b01b40358085011e003403d80a51d3a033c06680051d1e03a4059889b13122634075829d015a30e44c881f7131503a6677827504f61c9473640b3810a029403d838d0b1a0014047806d00d63a3c74e8eb100860d2c0748e6d0062035c3fd87a3208e1d2c26881f903f6228c05940e9800a0214052800d1d1e016407588a71146473c45481f7021a0c4407440eb819e021467780cd03b60014006806b00da008c45d82e9029503a614d80050daa2bdc3d98cc322b102ce5538aab015b2df41838309179901ee1b1800d010a033c066806b00da001403d81c70b460bdc04183a70ac639ac2ee83f115d202b41b18feb000a330c7e08fd110b60fdc2748b3a815b357432040838b46071c046861d17c62d0c011920907de039c21e407b815a0e3403d8085001a020c0598fc504260fb455840b3815a01ec06293b4815b03ac006407b810a00347b7802f000a0e341d3807b0d0e1acc9ef8a210dee09d40ce407b810a0e9c6618f6a801b023c0528085019e0334035806d071a0e9c607807b1f323ef40068fd51ea63acc7ef838d0ab2046c0e886870f461fbc3d7846f279500367de834b1ea6010c6bd8eb31fbe3dc42ac802f015a3f1c03f828b0ff21d7c3d6800d0ae2092c0e940ad838e02342d6861d1686008c8f9920907d6039c645407b981e0e9c04780a5010a033c066806b00da00141c6807b04323ac4756860b246901ee059807b1f2e0ff47c8407b81660f9c06280e9069601ec03e80f51ea2) (q (ReplayFast.packedGroup 6 0x90ea078242858f19dc32a85b70cea12741a78935176a12f4a0741cf839e195437483650b6e12742e986f906320b1c1a7c03f05a7003412242c7926a2ed459880b7240d073e2e986e9093a1cf432a83650b6e0c4c29d92670cee0c641a780a3143e073c0afc15f05a60b1c24987d4839f073c3058d1c869f0c4c93383191f4a0d3c30589d32751174e374864d0ca6110c2dfcc2f0b0b086c4538bd68acf004466543d1a24a09021b2c6f10dd206921aec9390bae252a13ecfdd04fa3e52060c5a505d501be30886eb0ba61684002815909ae2eb4966806f01820d749048be506c903062e9800502b2168426b92cd0dd62eb425d80c086cb12fc265435d8ba600140ac85a10dd62eb437d83d106ca007428940c180de174ca02406f8ba600140ac85a10dd6159c225858501820f4c5f28011002e01bc1ae45858df61bac2e9800502b2168426b92cd175a159c2c28365245e03dc5f2807306bb00140ac803f07420d7400785be8caf00140ac86150ace0612325c91d000a258a320c625088918be1d091968c5b1bdc40b462b9c5a0f9c6e643db87ce0f6c760461984360b2e30c8ac7000a2d1c165841f16590b2e0028b47133606cc8b287e91072109458f873910b602d41658a49236245c40ab8bd5168918860de800d17a50b36011844919010b1e16689db058e273223bcd6508ed0b3616982cd17b118665878233158d00f6981803d1959183e5c1891a8c1308ac12040a19e06028478245ef9f9202847df407b8bde01ec790803a8c0b086461b45ff8ff62dea05ec01723e602f22fdc5fb007609ec03845fb84fa3be229acb790a6a15d41168bd704ca1b420bbcdf302ee376a0f3ceef1e163c1c73681e71e0907fe870803b03fe37ba2f6c217042608642f645ef80f62a6c01d845d1e3d17b677a8f8908be3df2098c6f702610c161d3880a85ef0bdc18240db85ee036a2f5c2f7117517a617b862083c30bdc0f045e785ee2a5a2edc2f7195116fe17b87d284430bdc11044b785ee12da26ec2f709b9162e17b858a8b7b0bdc56e45ab85ee312a2d4c2f70e65045617b81148b4f0bdc5ff45a585ee2ff22cec2f71565163617b85fa8b0b0bdc342456b85ee50f22b3c2f72089153e17b85da8a4f0bdc293453985ee279229ac2f70c09149617b88f68a3f0bdc481451d85ee1c9a139c2f704e5081e17b82068a270bdc87144f785ee144a27ac2f70b4905c617b8170881b0bdc20644f385ee2fe2276c2f70b5113ae17b8bc489af0bdc68144c985ee2972263c2f71abd12f617b90a289670bdc8e844ab85ee3652252c2f71a21127617b8d1a88f30bdc680447785ee3292238c2f714f5116617b888e889f0bdc580402985ee00a2226c2f710e1112e17b886a888b0bdc3f9444385ee1eda220c2f70f2d10f617b859c87c30bdc1f0443b85ee1dfa21cc2f70e4910d617b872088270bdc8d4440f85ee1c3a1fdc2f70e0d0fbe17b862e87d30bdc31643cb85ee18aa1e4c2f718250f1e17b851e878b0bdc28e43c385ee1322073c2f701cd0ebe17b8434875b0bdc1f441db85ee076a0d2c2f70349064617b8190874b0bdc6cf439b84d20baa1ccd2df041d0e5e141803a872b08ac11d438b800a2232061c2f72542030c392438794de2c22130c261000a24e21bcd3fd1cb10d1e1a382ec86e70bdc60c419f85ee067a1b8d20904750d9e904861d014906ae02c803e82d70bdc11190e504760d0c1a2808f040d032e0d5816b0f1e1e443c28777019604ea1aaca4f01262aea04bc00d1941025604b8095146d0cde0df82e48207266c4bb810313190cd634a803a86531ea442f85ee859f26ec1678a1881230fac0484301838a44942fc89810e690bfe1fa81d684ab1d0c8b141f3945e10120f3c59b03ce1ee41b5417782c6397a09ac0051341045e1778be280f701ec8a0846908be402a079c00d00dd03969b780f281b70014135938b1362039460940a1807a0282032c3e705ea0f5c1f18edd00ca3b3c048ca1d06c20044009872280cb036c73c83e31dba157417a85b107ae036408b8ee50aca507c825838d002600d46ec81771dae31a422d813519763ac412a8b8900ca3a240f9827504f6024475141f39bb200c40f98c7c84ab00c483883af06ee130c88686170c524bec751881504f650520bbd04b006a37642ae942b1d7600f417f817683e703643d5877d1a5204d40998ed702ef4bbc758411781b639e401883e31dba157417a85b107ae0a1c180846109860ebc5c487ed0f561ea43be885f21064c149ec40db87c63b7417a83d7006e454c5dd91551dca045c29e853f143a3b3c8398ea301b605dc1948ebb066a3b5c1d3895b1bb23ac4015907704aa0a7c744874f0e0a2e340f9433586523aec01b83d722a60f8c76e8bbb22aa0bd450e90731d463b3c29e838d1dca045c2488459066a1fd41d483671d120a7c87e432987c63b741eb82f51776454c7728037022e455450e8ecf20e605dc75180db0c3614fc1d183a11bb23b5c01584590652110c26189e08653157440a880d0f5a21a419481d4866b11bc2388ecf21ee15048aa4331950e2e2208bc27504fa045c75143298b7e4f62182c51b1022357a180c2870ab6186c2309435102a20343d688690c961fb217ac3e70b09097600f825c84a3152c128424f803e1ffa047c195011d006e00d824e85e713ec27542f1801a) (ReplayFast.packedGroup 6 0x2e6c1c78c0f1f6d05be0b7817303210e263028c3704263bd217bc10b02f10bd61749349080509b617a9024841b069417e83ee82fb09b480b84691e49054e72483f71c79051e48594451461027e1a48748813b2d0457d8147158901f69e1896c80172a245e440038742002ca449257000617dc5b083c68007054ca15800300160e8492b805b202e404c6d18e5117763c949ed87ab0ee63b44a44835b004a027c7be821300fa28b4062809d02ba0bdc2e28cd30c06310a04fc3a12856000c0a9800b1b460d6c008805b24ae0d6429f8bbb1e4a405c8098e5127b61e8c823820d0436088c21f8f5880170e848bf83a11776054c001942b02fa0e2480b800b23963942005c55f1da200bc792846902c60a1c347881b0f56002c3b980c907ca027a1c4c3a100b505f60a980030742016c8074153874211ec2e14139883a04e2003c2151179000e1d0942b06b20d6c02d94891776368c817853d0aa6003c240838908f6000c00381530c1605f40a483f882fb3b3410b83e318b5054e00381531ba604964da91a30249054e30581491da639cc9ed82870f4a0f3c4268e850b1214c40a98215280e3a4a0a9d0c30afe10041ed40079d9e393c10c800680070e841ad800f06b214f41c4847b1776368c817805b2856114c1d0805b1b460d6c00783590a7a0e2423d847f090252241fa80130a82154c5dd902f285605f40328ecf1c9e0864064876f02a6000c7bd8ff902ba187411384c70a3505f61fa839d0c16374c6f5817d04320f9c0a988751c7e100636b84010a49114e2298ecf1e464034727901504320324143877088a70e743058dd307f33934729821907ce14621f0cbcf05d904161418104872315dc308856302b200fc1c88efd015a015c6714391966e25ac175436f8c22184c0ac85d506a6173c34d83e106de0fe4437832305120e445b291f308772de46d982ea87c30fb41f88b1c86df14741f48d7286272cbc3e441d192a208d42b2836f226d04664d289a10b72265a030ce6d1e1a01846f283e11e1e303c1fe8f0280c3018478640a1880e0462030c06102923c3a030c313073a0324013856301423c1447080610b4222fc7818ee9207a15ec47381d08627181c3058f0f01420ba478240a18ab20e74064805907560f743b780a11dde043c1898906886b1bbc0d2440b821e095c41343e18ac600d460e83a706c23c241f885231e150f46174818507da01be309806e877f01e401d43b18c8a00ea1cbc24f0ec107e60fc864a872b26a40c241d187da158c174842d0889001e064855d03a21d943d5800707610b3e20c82ce86df18a44c04365897600fa0d6c1ad058a073c66d8319063616020d6c319035903f6007801701fa25e210fc14303ee087a189c3a1007d0ab617682e50cf20ab426b84e2856746c411f417ba27e015c166411389c2044c97986ce820705ec08142a786820a24a3c4047808e102a138c7a90a6e424211bc3e10a2611f411b42638062098a136c45d08be00ea131c68f0f561df43d1880d050e350ca1a84f92105093e1408396846f1b3c0d241e780fe31dc693852d257d057e12781e70c520a4437c86f10dee1ba40e4856502be19840068237228e09bc8428c711912004c00e801920960fcc21d8365259a19d45ab83a8846f0a4400686290cc2072429d8bd7046d093e3748263049e1bc429d81e70c52194c0e48bd719f208ea127c2630ca618a4148836f04dd079e12784c10c5209b437886f9049e0a9c0e481e70dd212e4341836517ae2a14096800505221aa48da8c791fd20a8c07682b308a5093e37c81e70c520a440e4831304e24204009801d049e46ba1bfc2330639093e37c86f7049d0c4e136830d001a328437881e70dd2098c29d86a9072a46d2159d0b122d90a9e32984c084db1bdc0af41e783ce098e1488629235d079e1489267061a497c314826f0dee0be41318f71003a0c4c17786f918e2421464386e908864cfc21d81e684c70a44933830d0b01057e14886f90c5207242b2815f04e209b48408013003a1984127d04b094a0fca0afc5650c520a440e4815f224a15949fa866082bf18a4148824f04c6004c18682f90aca1bc437481c9054e0d9433085db2096216435086770b5e0efc4938f7114d6057c49842a78c520c342b281c918fd093e314829104de159437c86f10392093c1f982a7224a195a153c629061a15940e48c7f0df218a4148826f0aca1bc437481c90565093e1278291061a0be42b2862925761be437886e903920a9c1e8824113d20dfc2c285510a7616bc99c88ec87a3159414886f90de21ba431481c9224a0ace29d8bf316f10a9e18682a6849f0c342b2824f054f0a9c15a82b30869093e18685650de21ba431481c9049e12f4225868107a215f225ec1c90c5215942a886e90de2093c148830d0df20904892853b17e5093e4f4824e894b1bc4374853b27021f1a21dc6290392509468744358c5207241b282c1224a1822060c6d5018208ea1a7cb65047d073e37b864d0ca616fc0e742c7800a05648924243a096004c95c41cf8caa1ba40e7817302de4a8439e83650a760c4c32982430cee521421d92cd033616bc112843484870c6418986e90ba60d940e7817302de1cf433b82c70caa16dc29d849d17c6090c0148c09075200344938a6b02be3dc2014c02919a9090e0b781730cee090c20080290949))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c11a81f703722d6408d8b5d036e29440028915157a106459f87470e5a478c5aa84a518550b8e0dc8b5902362d740db8a51000a245455e8419167e1d1c2108b35084e2c9c2fb872d078a43542d887d118562a841de8b5483ef316486a41b98a1e109420b81c1164e2cfc00690ca828b06dc08d8a8316ba29440a2847f16a9046e0db8a510372046c5ac850f03ee046c6268b59036e29440d782e3107a114c29442e38fd6459c1868b1683ef046c62681b714a206bc5828143169213fc4d18cc301f644b208dc005122a046c2108b348237001448a91c3023506de1718b59000a24542108419166a2cfc2fb81b723822d720dbc1f7036e2c5a171c1f70c0e0b8c12241f783ee2cd421082e3122907de55e88c105c62454287842708322d645938b3f0bee0c6411a830b062a2d745658b0515c207dc2428c53090112962d890d4890b2d74286848196aa077430642e3800a2d642128417164e2cfc0068a14837313fc5a441b79692482c4d14145828a1cec002891503720b8c88781b708ce2d2223fc005122a443c2138419164e2cfc2fb83bd08060dd49e5445f96b22c5c541842b122a443c229c49113f64f2c20b82d9167d10fe9bd8ad2875f0ebc03a425f84be49821b8c00d0109044e00281130bee242a089c4010c2a1d1c089837108a50ff601b85ea82270014039405b80b6044ca1f843c86b7061c7b881330711044e001805b080222d408987b327ea28c4a07888c82271594327913714623004446405b80b60d6c00183a7096a0ff42e2838b281e3fac50a871b0e1a1ecc2b2904b0486004400a84f52702146c08943fd946210049fc890a86b7016c359856506b30ff401f405b887e368c21f941f0f66000c1ac805b06b61504009847f09021d0c22f826089034df42288d3088ff316c2488d7d0e7a1d1462f914b184d117ea078a2c887f507c359441d97522e945d1841d170101ce0018073007d1006200856300de10fc001944508a70014485443f8ac610f420080050ac601bc5f28407121510f6a01803e886b0d0495e441d817e26ba200c401116a102e50081fb11191006174823f080e2f6a1fecc0f28090fe676f82131f110fbe33a8c9087b7351c3828c8087a31cf49f181a4878f14f42a3867518410efe313906c874b00c49ce439da81e075a1bdc5650c520b1a10fc7bd0fb2087a13ec10504f901be2d085e300de177a1a4c69f0d4a2eda1a3c61904750cae2fc85f7263d0ca611a830b03b10bfe5c5800512350b9e99f83be85c71cbc44586e081b7036c05a859c85bb306c52d41cb800a072a169c005181e0ba47f541f3880607cc0708634853315746554291809601d2124c3290d1d011e026804682e70a44314815f0cc5049e09b8cba81e70a0c34a92f480eb03cc03a40f983ae0d0418b830d0632070411981270e8200fc248810f01a23284054817301b6047407c86da823b04d456f8ac916062bc455d81f704920b247b240f9835e105c5e8899915f62bac07c832b028604741649178838b22fc20b88b682eb15342a185de82e7261444441278e82049c11981c10dd60a8c10391810b89049e09381730ba2255a0b9c1730ac6177a0b9c23f045607143a085d90aa242d41d28741047e08ac1f483190df60c341a184f705d22fa2093c5790a8a169a061c6e7086902b605682d3024e05d43088ba1075205cc38980c282eb158c2698c3b26a217745cb81730752019c1a482dd12b905ce23c84ba81870b4c05680370ac606140ac829500f225fc0ba86110c2651141a0817308720c7c061822910a105d65db83490489049e1698a0b015a00dc2b18159024e173c38f829501b9049e01b8563030a05646bc8a0d19d6027c0ba8bb6815b0b4c01b8563030a05641d08299015a20ec1bd8127138e19dc6bc84d3141a3262093c1270c26027a093c0370ac60564093843d02eb1a0c14a82e6824f17742a8861107d20a5409340ad85a6282c14c83a1006e158c0ac81750b9e184c056924d22920a541a3843885330a6422c40ad82ea18441698a0b0c2614e41a083a1030a0564664823b06de02b4415845928b60bb20bac2d30742158c0c28d7909a630ec2ee90f7199205d411f42dd85c60b72169c3410c4221ba0d5d33f00f20182052c65f25f200ea031c1ab1c4e3f4c2428ead00c63f5489383a307fa3eda031c1ab1c4e00d4242835f0356389c01a8063071a0e8c7db910b1fa6156416980a50c0e018c7a689871216212c1f687ef106d0b4e0d58e27014a17dc01a806302b201cc5338408814b12140d58e27006a0d7c03182ff124e18e40d58e27090a018c17f8927014a3ab410980931ed623d46bc831905a50bfe0d58e2707464824031823e814b3f4c17f8559073a0ba47e08ead13e6221c0d58e27006a12141af839d090a0bfc0d58e2700c63ab41098f6b1cd6056468682e9196604247e88fc107463edc05283b307ee1afa1cec3c707a23f0430381ab1c4e0bfc01a84851d5a27cc1098f6b08163d341ce901087a30f4417f43c785fe06ac7138035090a47f417f86130c22018c0ac8fd31f820f1c1eb85cf0bae3ab464b892b00fe24a433882750c7e12cc7eb43c780c627cc48f439da4c60e3465e8fb685ff018c31c88fc80c70e740878f6b0356389c7568485001a03149398a7107ae3f0417f8062873b06ac713800d000a3f4c7ea860b0c72) (ReplayFast.packedGroup 6 0x31e07c844081272aec4d080c701962b7c5a3821d107a1fac9098b1510661e3409a8913038a024c581830b149d032e0638135122604ec18a8309149e0d545818143246a05a2049c50901264c8a063c13b16b605fc5278b4709fe48d44d080fb026a244c0d8830d062e2c0c1aa8adf0286090490180cb02ca1bfc626878b018e2bc4170867923ad05fe09a88f88277091409acabb0392293c0cf8b5b0a0a078409d878d106604d40e48a4f0352067c5ad8183162a46cc24884b106e22c9209dc1c903062c541848a5515be08cc09a8a4f0352067c5ad81c123e24f4c0bf814116a61b4c1a083452336081c0559235144e4d5c41a82c90f0a2bc409d86790b3e0b020f0c183162a08cc564819f16b6072452781351606050c91487dd0f2645a45a341c983062c54185819f16060c5456f8b5b026a2d1c0e2c64526e5067e09a81b503062c5418b8adf15762d1c91a8319149e13fc1868b0321ba09040a1878b0dfe1f648c782331591060e5a381350952060c89a8a4e830704d40c181ad24162d6a0c1c339117e060c27382e309fa13fc2748b3316b6293c5a9831b037a3414465856717a64a844be4183a8d204d20bac1b313c64b9a08ec53f0a96168429740f984d60cac2ce40e7884e10944754033806601d42f3905681b708640c14083977e018a023c61d2712011a035c19101ce01aa02ac6b3015500e62ae93ea8043158c002802126a217742d09471001a00e401f805518d6473c0ba85b107420e14006803f0976307c24883d7071a036c041897b062a188206dc97506d21292041c00526c6443c0418233062a0c2407c4055804200e40068005007e01542b0834880ab003401c803f0922001401091cf09a630ec0ba83d7071a043c2d8856307e20fb41a983a1070a07ec2ee80550c4225ec2f840558b8a00140e082330e8a25440cf81c506160c5406d811d17a2015413e41c58b8a00fc248800512f64d8c119800515ce071418488c52092093c5e841c5800a03e6549809d882e0272010c0210392071407c873d02ea17442ec8039000a4f8c5c2847709e61c7411d41c98072008439e888102ea17442ec86f7170a1ecc66d8549039103e639e80391102078407c871b0cea19e40e4c28d281d008626e800d0042070486580f8804300e40068021007d025e1a981891a5d008600284bb004202dc174916a804300e425d84050dd61bcc37b8175000a025c19984130042072413c870101762f4204bc6eb0df612ec0ba800d021e1c6c74883a107da45b404b85c5091e0c1c9c18346880b1bac37981750ba2176401c80050d0642344c2934f0992135c4a4831d05f614d21a3c175001a0e144a2419f838208cc2c64175800a05d40cf428d801a043c14690cb0382305a146c10f154603e411d419f800a102a01cc341080a1bac379810f000a0a3401c80c1000a13b45008405051a132401c84e3129a1bec375819f08f219dc2b185df0b4241b403d834689db101414684c90072138c4a686fb0dd61bcc0cf84ed05d60f4423c8677004222e427cc51300f513b62028039021e001415786d4851b138c20286eb0de6043c17682e5063a0f8433c84ed0bb208ec32881c50b4a0a342c244ed800a4d22271c40509bb0c643104405880a0d043104405800a003408785c50682158c5cb922c870b00142b182e907e21714084419f8dee001414b819e87074f2c03142f587060e142a393be84f3502418d948484cf0d040304241836a14a485b89c4817717ec1418278817305642b182e9080e101420182f50a5e02ec38d870d26a20d4c63a81590172008c3e182670d5e4f2c25d806304820c5c46d842b146512f600293e88927040c1c443758ada156410542e385c64f0c18c84fb068e108448642f19986018a16bc2d701550b8e1eb848284ef299c12b80350096008a053c4e7097a029c558850b04ee23f40028abb26c610948b883bd1fd6520405b8aaf047645ac1788573038229da13bcabf156a029c5588a37035e109c21583ff155e2aec1de82e3154251142fb836306ea2adc24991b3106a20f441087eb112e36945548aad0e8e09dc3e890d4814f108420f80a711f912f651b8ab9097a23f44c48ab5000a2aec39b80fb09524484419878d141112f625e842b157512f628a85170bae1cfc37141cf839e1cf428886ad27c6445a259c87905d6018a252ceb50bde38ba1fcc699015508561fc821504323a5a242c9ff15f2018a22ecd891d7503f607e89f684c7041483e40f9800a03e212ec45d04c502262d1808884431c4c1104251802209720c4c67b04a1023e0c4808e8037006400d432b800a0caa240c4ed0aa1092e511824a81370b8404d42b78e0a149a146c547056d007e00f828c83f700140fd447f806a2e42192c32509bd11f6a118b8e84431c2c110445f8e7a1bf21ddc61f07750cce2ec85aa859f0b3c49b42b5987643f2106c333056a0832229c7b318b911162f3870485c70ef453f41dd853a2ecc0ee8279807601c413c85fa843f188c320420ba34a49d20fbc54f000a05642b08e0d0bc6137496f41b988fa111209cc20b027224220dbc3cb280105161a08f7082370414a3640ab836e046c0558b1708be05140028b3508422452055c11b036e29440dc8b59000a245455e8093150608d456580ab03ee2c148ae821f0f1507de17181b916b2001448a8419167e)) (q (ReplayFast.packedGroup 6 0x1a2c348859700824362004c55f02c6017440d8c3d018638cc004821307ee381c5ee821b044600a204ace431bd2097471f4045804a00ac817801f072e157c0e987ab00260fc41f683d7008a390c6f48163196a30f470a8213128a38148b685a310fe190a022d02f003e0e5c2af81d30f4641a4823807f012a03cc088804500c2377c1fb84d10ae2350410d82a11bc22f746f14111a0d2411c7148df907ee15c41da82a10986251470d40f39c6e379c0b181cd196a084c7098e0305f2190a04ac07f0abe007c1cb80951c6e379c0b181cd196a084c70984371c05025603f842f205e0e5c2af81d30f52217c3d5877d0f4641a404a8e2919b237bc01683f7076e0ed429b85970b32133c32487e10d161a444234095a05e0e5c2af81d30f4641a402283f71a8205ac6f0406fa13e37c2022c07f205e0e5c2af81d30f561dcc3be87a320d2058c44a81cd196a01144a284c30f7501161cb829d029a0fdc1b38bec8057158ca0683a1071a004c01283f107da0f5c00f802f005638847158e291c4615b403f83f7008a1fec3d187ef20d20db41da846f098613146628e24808b09d483c806c8057004c0178563281a0e841c6802507e20fb41eb802b1cca38f4724804300fe37f402288030f5a1fec13a90790cdd011601283ed1c92158ca0683a102a60fc4730803707ae35041db83b51c1e1644262882710fe394c00e858f061e0442015c02f0abe0a0c0e987a30f5241a442f802b1c7238dc718869500fe34cc29885330772427c2788646805700bc141855f03a61e8c83487ef01e6391472e807f07ee0edc1da8531098613141b68e4f08de3312009c02507da158c00f8ddd1b9a37442af8013281a37641c683a10d2a373c1fb875b01e5004e00f8dcd1bba40bc0099011071a0e840ae4013804a377400f8dcd205e0fc46eb81551b8a11a40098dd90abe0a0c0e987a910be1a5484f85330c2e34cc228838f08f6373a012c01f00060c14015809524ae41541c68025037207f4200806f07ba011471f409580560c1450584010006007c8bf902f071a02541f281fd9bba37340aecdd901e6373a04ac56306c200ac0dc847e80df158c037402b8372000c505802b0ac60d840088015012a07f4037815c83fb158c00f8bcb1dfa18ec41385cb23fe1f04953866d046a270437d8fd882bb282c01584010ac6007c13586fb262a3bfa04ac563080201bc134402b8372282c2008003003e45fc1c680210056181c05c8021217900ae2ac802b03fa08dc0308fbf1f6a290c754880902ba025211bc02b049e1fec3d2884d0a56117434a80c9000200ea0fed2c1198e212c20881fc8373158c1b08013002a08dc13c92d51c1a114421681b884f308dc2b18361002a004c39f85cd0c2216a428986c7175908de2b18361002a004c2f092ab26921bcc11b426b84d23b747ec8f311f0e403481381330426439a134c26907be3b3c73c825d1dc909a68018f1904ba3fe2120c29d061249da080c1010761081e207807a83f7018c5de836883c3005c008807483bf39644328dd483a32fec25d41c9a4fa12ec96f80cc82f3007c01f40bf9252235c05f892482ab37146e9825d1bb905366e582131bfd030e40d880901ae385a060ced7079e3a1a056c8590185027e23d82f481131aac04f402980fe0edc1da8531098a077c6fb401f97ca03040aa801f00520e84904890a8053007c0e48ba1068205541d486130bf2158c060806f262a101c0d28391032a06346b1802905d5007e0e485d702aa0fc405683ed080e184c5d085f90c0e0d04060814d06de0c8c1938089045245b414b801f12f605e419f851d075212440e8910f0c1d05e62e783ed06a603040ac8a0d02f2025a0a6c1c90bae05541f880ad0b9e184c2fc83410ac603040ac8d2503c21c4c0a6817909160fa469741798bf20e8425a83fb0735053606083ed080e211406081550ac60d040e48ba10c260fb41f885d70b9e02b40f085f903f60ea419f814d02f2063411891f31aa2007414b84f883f703040aa85630682072430985cf03c20e8410382690d9a1b2c0fd420782aa12442d880c10ac60d040e4861307da0fc42eb85cf015a078435c8407058a081c0fd89d7037610bc10b8bb1128e25bc49d833b26da299210bc4fd065907ee0e486130bf214740fd4207861e0c0c19b817883f7055424881c90bae0fc40568ba106820304162831f052e07fc10b80c912aa22ca0f0c5f902b210ea0e8c1d1221e25020e8c1ff042e084c0648f8711c23dd20aac13907da0554060877883930d040608244838b10944df40c1839200841a08067021e00142e28bd30daa06340de82ad0512158c0e886f30dd6030482d81c483a3312419141c98682019c08781c91d2208ec2e2825f0ac616120e4c34100ce1222060c23b0436229c1e880c0838b1b5427580c0827304e40028bde814b1b5c05241b18432085a0d4c07911b201820cfd1b10475017e58f890d00be266a0c1c5cb0c2905fe0b58a6a82cb0b74173414387ee0ed209dc195031a113207cceb51fba0f9425240cb812603e40658319000a116449984530d6619d43398811072a0e840a340f9812622fc07c41358ada20fa07cc31901f20d041858135028a1d0c86a800503a22ecc8e3841913320b24575413593122a9c55a8abf038a2aaa07cc30b037e08d4072809b0cee15aa065c2e119d1) (q (ReplayFast.packedGroup 6 0x144c222807a81ab158c00f8353006e00d40168173004a00fa05cc07f015b158c00f85d70dee009421e407f80fe1484516835d07da457a050c5510a5e15dc4c7408181ce060203fca910d6a0e842b18a910d6a498c0bc4033808a163c056807f02b200dc0198563003e020401283a107da07cc49885cf08a625fc0504081808a158c8aa80ad003e01fc019808107da011400f86b30b1e283c01985d715c201e414989d700c614048d340ada60e011203fc04500424c1a022c033003e011414e802d0172035403f840116da08f203fc02d003e02b405c8045053a00cc2b183ed0ba201fc57087b3170a51c4464407f805a007c05c80d5008a0a740198687188e00b41f6801f015a02e406a8045053a00cc2b1807f176a043c55d842516d1043e087801f023501fe00f8eb100fe2ed208dc07f184502b601680b901aa02b205cc11b0042007c022829d006604741d080b91261047608d8021003e011414e8033010324c404086b482370084016801f008a175c01280731a7500b600f8045053a00cc01680e9030a046c1d19445000a2eca08dc02d01d2007c022829d006600fc002818507425114012801f08a623fc004897515ae032487640e9805a02f4002801f008a0a74019843f001102f6002801f099500b68ec801f008a0a740198563239e134c01680bd054a2ed205ec02d015b007c022829d006624d2016c5e107e2158c2698b97239e476400f8045053a00cc010835312620acc836802c808b158c00f80450042056405682e909e61bdc63585e126a235e422183f106a62e7405e8081077e0ea415a8b65004208fa05ec01f015a011407486f7004231ac05e88810e8a0ecc49f920b11c503a602280ad0dee13cc01081590ac6007c08f8c6b26a204742218080817b0114056802123721bdc02280ad0042007c63580bd11021d1461f8c550836251a05ec0ad008a00842f082e906a6007c63581590ac635e45ce83f109e64d442218081077e0ea415a834e815b011401081590ac6007c30880e9074202b40c281f701860d4ca3b86110c260f2c0fb87d107de110c35c83f10b9e100c22c849102b218dc2b1801f0b6205ac47d80bd257200640f58235037604344688217128104365d88916817b16c405e831506121ff4458882517ee2ec205ec6b902b208ec0dd80bd0f9a437c18787fd086102b600f816d0b9a02b2074c0450ac6007c1ac802102b2007c2e785d7192e030a022c10d008a184430981310dee0f2c07787d1023603a40b0c1850c22100c0028778823700141f788ef0ef1043637b80450c2618441e5800502b2007ca0f85cf192e1e0206ac01f0bae202c077803e808b158c00f91270dee13cc9a8804518d500ce00f80d5017609d4019862c81ab00cc13a862d04ea163c50780330ac6007c13e80d5004a50341d083ed004202e419283b3021a23e454e40d5803e4c1c0408a0f04ea163c019930705d2007c01081590d6609f401b856303e6255c08685d104c612dc9e54033800a056413a801f0c22184c01983cb01aa1f049754033820a00140b085d7003e02ec08d8a0f04ea163c1f6832504fa00cc509806c82c3007c05d8a0f04fa10041f2811a81ab184c308827504e501fe00f8feb080e51c4474871b01aa1ecc03f40398abe00e20aec7b12255055601a83ae82a7080c2de414d8d2a02aa0a1cb8124162eaa088c5e90b79042623284630075041e186831107c100f65fa8be1030e00f45c440f38b0602aa077d41f0049033681e81e50bf2056425c84c129161a9c12a81b726f9030e2b1865b043e31aa050c0cd0975027e2bc82d0812b012c02b83a881030e8c01f407f857a0da2037c7470305017601a8290808b110c01f404385361162016c0ef0f6900ae01583e707ca3f6a015ceb307c63aba014ca0306bd00262b1923b004a0fc41f683d7003e004c0158397205e0024014855f03a61eac01680451c0a084c0214045a05e157c0e987ab0ee61e8c83483a1008a01bc1098e0b02c611a402e8cb51c0e29cc6ff406f98ee1dac0b18e0b1a82105455740459bde37846a0859b07ea0dac0208dea8087390c6f4846907b100b6012802b205e007c1cb8013001200a42af81d30f4a21343d4885f0f561dcc3be83a107e20fb41eb802d268601040ff8095008637ac7128e4d1bee225472786950ade28d421485868087007c30d804300ba01bc03040439c52427c72e40418742027a016c5a3021e0fb42b18a11014100a61d0802507e20fb41eb8e61007639240b1805d00fe0734729821308f6383c80882f5057200440834009804a00ac817801f072e004c1f883ed07ae158c0048e2f1cc238f401d81531c92058c02e81e71ca6084c70781c70b460d9c6868e65047215642b6820b0086181c6fe85dd045a042437983330a390026012802b205e004c1f883ed001200a472184691bd100a60ff801f072e157c0e987a320d21f141eb807f005211a471b811107ee35041db83b51c161644261887f128a0bbc13f8e1a805301fc0ff801f072e157c0e987a320d20f5c6f383f71a820ed46f084c306ce251414e8ad680130094015902f003e0e5c2af81d30f4641a400983f107da0f5c022809500fe00246f78deb1bce13140a1400980fe0d342af81d30f561df43d19069208e007c01680091c52336471b8e4d07ee0364841824907760edc3a5808102c2) (ReplayFast.packedGroup 6 0x26441881f500790336006803f002a00140498417092208ec02486db161a44d442d4045816e001404980150db6003401f84910e6e13fc02240b7800a02c63b38092808b44ec9914015802a06f40068005016e02d4058888d03424d8c9e38bd30042137418a8bd1008a0d4483c830b04120514082834506e5011600280b703424f1c26e800d037a2f4c05a8b310616011200ac1bd001a0342005c00d17e900064cb8565002a000432f851b061e4b7c596904b0022033491d915301d60c54107835b028500060008015001603c407c899681e30004075c01525e100ae79881491ced0056354805a801715948a981731a4a412c00a8011019a000c93e865f25be4bc4187831517f60aec20e820f132e2dc47b84001801603342b2923b01d61aa4015800101e103ae3ac904b002a004406685652476000c93e865f25be52e413a80eb07a6333c0c980fa81d709b424b8ff11dbe172472f400b8aca454c69280eb24762cc482580150022000ca0f80fb0d3e1a9425a8243001613d40a3402b819a412c00a80110aca48ec001941f22a600ac3ac80eb1a4a03ec25a824305e6002e0a79429001503ee2b2927d25be0742066c0090a9d00ae066802b07ce3ccc0998e5e81f3146c2b291530802291407c941f24762cb43ac838d019a03ec79981251e6103e62b2843c81e303c4002842111a50006000850300b500060c7851b00b600ac8a9800101f20f9c06640f980b6454c28d802b000211ac02d91530a3600ac000868701f204340018d5c821b146c02d9153005600049fa811881f30f9c56840f1883e260a000c1771e663b7c81280c9000101de006807681df00245b04085846a02141a08009000a0c5c186815f0dd203bca0e81d901f2095c10484bb017203c462040f9846a02140af834101de0c5c18681d90dd250741b240ef801216dc1a083190e7e08d404286e9061a0c5c002815900120eb40d280e50bea359407740db81b651aa078c14514d603a61fc8b88810b0c5c004830d000a0d0c18c80f1010a03a4847834301e202140aa81930012001411a8be509960c3418c80e90746056413b86b309aa16dc243850b05820ac40fd40f1846a2f9418c8009061a1cfc2db80e50d5e12ec0ec80ef86d23dc40d540e994ce095c0ad815481cf002403440d584f621d2067c4911531033673b8eaf0266375a04ece2d0c1638aa02bc005157600349b190cb084a0704557823b00930e849044047800a093407d8bb8808b139c0029363013a024a014c005033900365d0800c80270aac221400d8026003444f8c0f019e05540148193006a4044929912723961acc2a083f309b65122014c193006a494c359944909aa00a2009c00d0982004c0eb8c0f2411004e01a80750092303c0f080cd00ae075c1ce82d3008e004c022919e819b015c01a800d181e01d402481d7073a004c09f4057981e015c90481d680af00d403a8049181e078400681d7073a0b4c023871b0982015a03fc00900fd031e3a3830b018d013625e804d019a035416a800901aa16dc02684bd019a00143a3825718820da42de83292619035625e80cd0012001403180d5046a0c2c12b8209028a2efa06ac005097a018c02680cd00122efc149823b0bf225747b880690cbe270c05d40cd801243d205ec70d0081020e3a18040809b013406183150106319418d8315000a06ec02680c3017a12ec4c2875d033e02b630780af14b2080497387e91072518a026c04d062a02f40668985018621e2026c04d18ca0e9c031404d800a0564066849104ae002401a80750bca013405640cd818612ec9e58c65019a0e8c004836714d5033606180ab0012030c25d93cb0b6e02f418a800500c60b3c15e825b061e31941c682750c0e00d48398853074a121410c80c08187002422b4083a266020a05ec005079902e60318f710fed02b62db848c814300242db407b80124fd202bc48d00ad01ce00490d480af018c7b88494808b2e24535839317c1010e39f8041800a002469a4033858a1a6435b80aa805b002412a40258cbe465c18780110731006611d8227052e006437483e080330a5c11d82271aa2127497840138c06365a004c0ad004a158430880190012004c0fb8c68804b00942b180190012004c0918c68804b00640048013004a0ea200cc0bd01de004c2eb8160802700641d086130c22006400f802d01de173c2b1940d07e20fb402081a7002603a41e287d1089618c426f865c805b00cc016801f0032015c2bd90af000a0332016c5f70066184c0098019000a056400f856324ae503407783ed005a173ca0883c5032a06340cd855101420884160838105fa2f0c61640338742006600f8c0f007d004e00f80050bae01ca004c5d7030a001400c807f0742511442280b900fe010c2b180d506c2007c22980ab0172006403f8043074251141d3838d0c0e00cc0048013168218f475f8ee50ada4c0c2ac928c806702e400c807f00860e84a22800921da18f408640098ac602e406a8361003e01fc021845300320e841d39055071a002406489170c7a1ca407c8033007604cc46a40338922007c078907300662b5449b846d062a06bc47840438ac605cc0218044803301fc2b180b901aa0d842e78159003e325c061807f003e158c05c80d506c2173c0ac86130c2200fc1d19445108a41542b1836100ea005c00c8049012e)))) (q (q (ReplayFast.packedGroup 6 0x48a0b3c0090f3d031600480c48257002430a4123816a092a08ec3ff008901b6337806c81fb1574852827122ed00a60558ae500524dc458c40c1862e022205fcce100ad02e60b38961219102be312887680ff0cd403040758ffa115408e4069832202bc09f81770f9e12b451b401d818205d408e401b803601fc0049283025616dc2fb806927f201d401a804d07460c9c0918367003a02e407e930d0eb901d600d807f007d006e03f80090256019c1d4837727f20b1494185f700ea006c1c682ed04ea40bc1b180090c0e4f2c05f80fb8156030407d81758192395c0928e5881f700640148175007902fe9e580090c0e42bca03821b14d6077c55a80e3017e0bfa071c0c91db23a54210800680ff002409593f9033e12ea03ac5f7003600dc03a80370bee01cc03f870b00124fe401f83a10246038ca0c407f80e61d1c00493f91d3d002e00580fa800b001403f40ad800a02b2040c005010102be00280ae83230014100413b800a04ea0c7c005180d02fe00280be831b002c0e44185800a06a2035c00b00d5060e00584808303002c0e7417b800a07720bcc00b07b505de002860e82db002c17b4161800a1ad20afc00b02f5056e00582cc82b300144b44157800a1a9a02fc00500bd042e005810a82ab002c4f84153800a132a08ac00b0229053e00281ba8297001448c4149800a2eca0a3c00b1379050e0028844827f001452c4133800a0ada098c00b173904be0058c808247002c204411f800a052a08ec0051155046e00288248233002c2d9410f800a1de2086c00b2825041e002890a81ff001428340f9800a0aa207bc005182903ce0028a3081e3001425540eb800a471a068c0052611033e0028a90819b001446c40c5801644da05bc00516c502d600586ce8153002c966409980164cea04bc00508e50226002824480af001411f4047800a070a011c00b0045011600288fc807b0014487402b800a2402014c005120900860058550803f001449e4019800a235200ac005122d0036002891080170564002c00d000a484405a803c800b00841a08005052e00641934005801a32840108029051201144db8295068200642e2801f000a2f94191821b002a02243518153245a4af44d587150daa40f400584b512f60b2c28b851d042a02a40ff8a37008e00aa00ac057002a0014212809280af00845f280050132101c446800d00422f9404c8407043601141a08bd300320c8ca2f85c5158648b4102820305960ea41b18ca1003e0b1400283f3012e139c02b4099801a00845f2804506822f4c00c832328be1714561922d040a080c650809920e2025c1f581570042006400f800526c61ff407f4099801a00840148045068200645f285c5158648b41c6816b0d0e0a5481782751942433404c917107d625ec0ab8f5b27be406204cc021003e001403e851b095e055c80d4045808a05ac04c40a9804209d400f800d018a302a04cc0210682006400f82c5257a36c4046c97b0a2e0852022c021001a00a41a082eb051200646508005054e0b0c38d8045002a126c25f81a301262f7ca3880f307d6071480c4045804200a4153834105d600641628005008a024c20f8312808b0034650802100520a241618713068200642e2835117ca0c8c58d8892805300848988019804200a45f28019008a2f8c203821b058a001416580930db602ac9b280b6808b00640108be500522f8c20381a3003200a4006802106823a445f28be3080e011426386ed08f20ea41b1867709ce086c16280050596015e04986db02ae02dc097948e808b008400f800507e62232014c02117ca00641bf8297052a02d410d83411d22007c002823100520bac15784c700ae011404682d901322aec5df8a370152182c80c8c311e5502a67968ed902c6406a04cc021003e4c32046c021003e003400a839f0042007c53581ca80af00845f28295052e086c26088c7008b0b2c010801f008a08541c4846901b501160029362805300845f280b500320d04748823106fe0a5c14a8cbf0436007c002873d05be03dc81e800b081a00a43518479098e1b1c165851d0bda4d8a014c00d0751002e010801f000a005400581f8803300342e28021003e1b2400c830d04762f4c649945f24de041c1888603044e18042fe825f0aa2008400f800512b60e2c1a88029071207e200cc6c9001a1714010815f060e0c3400c403d97ca008200ac005012600841a082c5000a00f450b8c2903661ce49cc87e91072105c002801514f2011444c912118d901161308005119a01140cb801500420d046148a1700ae318c6aa8c6080af29e401082c50a16113c6308079103a257a022c005142e0874636403d8e6e107c0068a1500420d04002803d17ca101c1d5804505d6015c046833d188a0e1c8b391710fd22c8c41c87e109de13345ea842f019d02360108341003e0b145c48331011a16b410782a70622370a02bc02106820b140028b73146e2dfc24c9171173211d2022c021001a2f9450a800505be03dc188832f00420d049c88139161226fc5949171101e2c8a01ec00d142a00841a08327063a1b2432883e08043003400a8005012600fc248842500422f7c9e390cb03822c2411d910f22e22372010c0cd001a00fc00a802100ae00140498737082e17146508491018a07041198191079202a436d8a1b158a0e8442d80452242) (q (ReplayFast.packedGroup 6 0xafc25983a100150076003802d008e0c9c028829504ea145c033902f003a05ac21a401d81060bac0178067058a001c1c680090c0e26e45af93cb0039014600380fd005e00b402383270a2e0fac1a980ef01be0a72023c0fd005e0d4c8398007008e0a244968083005a139c00d800901da3dc40314047800e0c9a016c23b008e03f4017800907e60d4400d802d24fa2fc401780fd06a2011c016927d25be29f42fc835301de006c0288b6500b64784097815f031a025202dc02f005a0024003801b12f60854031405181fa00bc00483f306a603bc003801b0e9e05e41ea4047805e03f41a980ef000e006c028805b00be011c076813325c60ff40008179044a25ec00486071fb23abc7ed8fdd1eda155c04e405f80a2016c0038047005e03f41a980a1000e006c175874f02664ebc1fe822902a9016e01780fd06a6001c00d802d008e04ca028c083005e006c0768051097600bc004805b00be40bc028801b071a181c1d4838306c644fc9e582ed04ea03ea02fc00700b200044ca832680a3016c0178051074e303c6a5405180a200fc02d802f00a20ea4017837d025a445483f80fd00120fcc1a8835301de001c00d804700d62d7c3bd808702be0624145405180b603f4017800907e60d441a980a1000e0e84023806905da01444dc8c91271a297c6588be30245014601780fd06a6016c1d08007008e01a490e800907e603bc00d808702d6017c4bd805080d3487409680fd00120fcc07780a10582307c8f0805f89b211c40ad405b805e001c00d82eb05e2124403a4051842a01a2026c0b509c20fac0864029800e002425d930d02c9001e07e802f0142001c02683510012006c028805b00be17e411a91c101da053c01f83a1097602b47b88223192204640a189d107e6139c014405f80b6014407e802f0142001c02683530036017c01f823b074212ec0428315037e0374063817a80bf016c11d8085062a197a02dc0070c0e1d0c06180ca80a3001c07e802f06a20144016807b08a603141bd898080a303bc003804d007e001c07e802f06a20d4c1d084bb130a487460f850d0232478422481e90045001e1a08007052e00bc03380ef248a016c1d4400781de001c05e80fe800f020c17580fd001200bc00384bb025a0c6c050835100360a54a54823b045205ac0f28171023201441c480db042a11a40a1405180a200bc162801b02ee2dd423a4007863609d4028802f00ce002400d860702ce12cc1878007052a40bc02f816b14d6038c0a5813e80bf00bc03383a906c60284162838d0012181ca5480fa80b703fc172837b03de2daa028c0fd005e019c24883a901420d4400d805108661d5414b8173005a060497988e511d21282028c491005e0284004801b02ce4f2c1769061295220a402d838901b62e2423380a302b100be01780e6802f005c0f18210805f01cc54680f1005e017c03984c101fa022c02883eb016e2d7c05082c3021e064c0c5819b02520f041de816d07fa10cc10340b780e613044fd80b700122a1c535405180a229fc087405181162d7c03984c1021e17dc0a8805081170a24078402f81e2265403981010982001e14f827501fa0f5c004860706f2022c6ea8e59022600bc003825917c63822089c0fd07ae002430383790116375472c8e19214a00bc3b680070f4614dc70487c5022e094a080c07313f503c607880e780e6039a078d05d00e71d0c039810e80df0784037408b8012181c72c8dd51c82164c1234087810e022c07840ff85da1d0c5ca82ec81fb041c00d8138805302ac01484a7221d032e065804080d3124403440ed81fe1064a6440d58796509a051c0db0d2629aa035c00901da18cc8a78023058e3614035409d87ce04f441740998c8a036c080897f0b9501b62ac8f7101b6061c5f086951121018e0bb8bbf221d016e5df89c70145000600080110002016c05086b700c6303c01a81e101324f2a02dc0cf181e0582012c6dd050e01b2008c3a700ed00060028e2d02760004714805b1c56182c07e806101aa00442e58dcd288e02740b1812505322aec51b838d0d0e044c8e0802481fb00147168e2b0c160004714813b1b9a511c01781250a320e346048e2e81ab00147168e2b0c1604ec03080d50946373206ac005000203543c18e2f006238b471585b506ae3884317803e81ab016c0028e2d1c56182c09d80fd0b26388c4098e11288e035207ec0051c5a38ac30585550276170442e87ad0d1e213c01f8e2f0c5e388204ec005000238bc3c18e29027638b4030839700db11a407e405b9b9a00147168e010b2a04ec715860b09450006036806100b604ec37c809d1c460fac0488001165a389422d8062813b016c2b281731c2201b40308dcd000a38b413d8cfc80db51cc02dc153006e016c13a8fff00d9016e6e6802f000a511c7168e2f0ab604ec67e81d5013a388c3d383eb2132044c02d8b2d0b8e18f464641539b9a0184717813b000a38b41cb8cfd1c460fac0488e2508c22cb209dc0050c55039e2608152818302a435940bf836205f4799900f08c240a2021c0c1062e010a054c0a901ce00fc1a080be81cf064428f40bf82ea0222054d24901522e846ae40a981521ba424e40a981ce194c32686f90caa30840548679078e001401a904b07e604ec88680be832319343298585058e015a0bac64d0ca60b1c07341238012) (ReplayFast.packedGroup 5 0xd0c06d803b17121a54162800b045608a40ed800304ea02ac4a89145000a2e2481e90fd17c22fd40c3856d1515000e01d8027041a0412000ca87000a00ec1628003000201da001c005150e2e2401d82c5030e40bc1ad806d000629ac3598031206900ee0a28008807300c44cb40358452002a00bc017007d00c60198423003100968d8800a800300041d38005071a093c02a8485007600d41d1803100a2408401c83d706a202e467e80251ff6442480c40398002093c1d3800500aa121401d838d00620e8c028803900ca2cb2028c6950c160dd47f7403980ae33f476b403180020e9c02a8005090a093c018805119fa2582018c00100aa1a641d3800507461a5c7fa803b006200e412781270bfe034c06c80d70f46405403890470c6601747b084d10ae2086c14f826f048208ea02ac3a700a9015e8108ffb16421184048900680a31a5c34c83210212400c048902680030164000403b80c200ec03f86971e5501367b882810711011e904800a800f001c0404041800e063a019c007012500be0038182805b001c058402b800e047a014c00701f1009e00380f68043001c9fb401d800e03ca00dc007019d005e00380968017001c02b40098112001e003873f010a0102003c00b068203f4017800b0e8e04ac2f985f5046a03bc013803f06a20e840108007060207b45cf837b0c661b6490e8265002e114c014400781fa00bc0058747025617d42f98235004e0d44010803f07420d4c00e80a1000e006c004811d030e08bc30e936f0686023c17c83090bd60fcc0a485170242189c08a4027804e002c0178009074e00b4037802a805b00bc00d811c805702840048a6b00662e22013c001003b002c07e802f0e8e04ac2f985f500360e34004860700b200fc1a883a10042185c0138c95023a00ac00e8eb31d623aa45d885b5069604d4960402b80b203f4017800b046a009c3a3812b0bea17cc1a88021007e0e8424880070056030c36c9441016621f4184816910320504223804c805700bc005801b046a04740a187470142001c0048079005a040c5d880a5071251dc04d83430221009e02c802701920074015802d805e001c066807900161d1c09580ef003600240a18149002a006408e80a501d602644fc941c805703f4017800b0e8e04ac2fa85f3046a0d44010803f0742028400480c30db251048cf846f186a0c24072401d81fa00bc0058747025617d42f9823506a20084003801b030a030c36c80150236050c05592310055002e07e802f06a2020c003802d0a2e0fac00e847d032649f4050800b09221e82005c0fd005e0d440418007005a145c1f5801d08fa064c53e80a125e2))) (q (ReplayFast.packedGroup 4 0x159426094b925be0e84023802e800305ac0028b8900020e2401d800300120ce413a800f05b61f5c3d49274801f00241a0800102d6001402e835a800700241a08027000205ac002804c800300241a18345068200440b58001001e000c01b9073026207c429e82a3015e4512001c01100120d0c000834102d6000c01b9073050a027c21c400f801e013c21c400380120d0c00880031de207c4007843880070024008816b000a15d40cc800280230024147829502d600440028001068a0c5c18a8023211a002c115822903c614e40468251006e051a011c315052a0a6c01190a90e21008e0b580050536036c01d814d171100460008a7f020d001e14e80bb004d00060028023150e000401d82c500220d6c005802d0092001a011ca8700760b1401f8011950e00ec0008389002229ac09b80198032004e21580328003006c00083c1006a008c0b780530025008e000801b078200241a1803503b60ef403c830909ee00dc01140138786042c9024003868a00ec013800301c20412000c0010096004c0028a870076004401c92db25c208540d68482807300241a0800506b600e2025c013000a2a1c0bf80e90075004e004815700260d0401f804b0b15004e00080a9001608ac0028a8700260854054807c80630b5c013400180122a1c0008005068a) (q (ReplayFast.packedGroup 3 0x124a000c007061a0c2400880030e8a01041a08343001e1a7c002800102ba04448f1808c801f01e401380bb00f2001488982fb05fa02fc28d851707d61392003c011001e1d0400f801706820c5c03c8cdb0f661104003401f801e000c05484ba801f0044248811b0082002c0078029260213f4419886d006648cc20b842b003d005e25d80038022000c01280208007006425a800b002e02ac0018033085603449b2401780020d044c2401180160c2c00d800f800225c2001d1b1028500060b5800500760004001856914d61a645c44003802e0004343816b000a00ec0018009062e0d145c4869501b6003c11580d4801f) (ReplayFast.packedGroup 2 0x800300260052001c0190056007400981b5006601142dd800b003646c48b8803d001a127c07a40018086002418c800100060014054834108bd00060018341014e00ac00080c08007040c03c80190062099a000c009000612ec0038011000a0c2403c800105f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37615 : (runProg 6 (evenMask 217) (s37615,get4 s37615 0) p37615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h18 h20 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R Z7815 u116 116),(R u1 Z3 1)⟩,⟨(R Z1048 u17 17),(R Z5020 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2016,(R Z5601 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6781,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1302 18),Z5157,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2224,(R Z5800 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R Z6920 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z475,(R (R Z4771 u20 20) u84 84),Z475,Z475⟩,⟨(R u94 Z1482 94),(R (R Z5253 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 Z2362 48),(R Z6096 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3233 63),Z7106,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4916 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z5364 u86 86),Z1808,Z1808⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,⟨Z3432,(R Z7480 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7847 u116 116),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R (R Z5040 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5682,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u49 Z2932 49),Z6820,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z270,(R (R Z4122 u20 20) u84 84),Z270,Z270⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨Z3101,(R Z6963 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z530 15),(R Z4791 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1549 94),(R (R Z5271 u20 20) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6236,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7159,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u98 Z1846 98),(R Z5382 u86 86),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2732 113),Z6656,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5062 u20 20) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2107,(R Z5732 u106 106),Z2107,Z2107⟩,⟨Z2980,Z6858,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4246 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,(R (R Z5208 u20 20) u84 84),Z1392,Z1392⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5956 u70 70),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3140 63),(R Z7010 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4852 u106 106),Z618,Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5291 u20 20) u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2527 113),Z6286,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7305,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4966 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1901,(R Z5410 u86 86),Z1901,Z1901⟩,⟨Z2774,(R Z6708 u116 116),Z2774,Z2774⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3826,Z163,Z163⟩,⟨Z1271,Z5091,Z1271,Z1271⟩,⟨Z2146,(R Z5761 u106 106),Z2146,Z2146⟩,⟨(R Z3015 u106 106),Z6880,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4742 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R (R Z5233 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2344,Z6025,Z2344,Z2344⟩,⟨(R Z3200 u30 30),(R Z7033 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z682,Z4882,Z682,Z682⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5316 u86 86),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u113 Z2572 113),Z6436,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3345,(R Z7396 u116 116),Z3345,Z3345⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z4989 u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1934,Z5539,Z1934,Z1934⟩,⟨(R Z2803 u86 86),Z6733,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3613,(R Z7686 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,Z7835,(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R Z5024 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2028 u104 104),Z5611,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 Z2865 40),Z6788,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1315 94),Z5164,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2237,Z5808,Z2237,Z2237⟩,⟨Z3073,(R (R Z6929 u70 70) u116 116),Z3073,Z3073⟩⟩,⟨⟨Z484,(R (R Z4775 u20 20) u84 84),Z484,Z484⟩,⟨(R u94 Z1527 94),(R (R Z5258 u20 20) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2367,Z6112,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7113,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u97 97),(R Z5368 u86 86),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2670 u20 20),Z6588,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3439,Z7484,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7851,(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),(R Z5045 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2049 40),Z5709,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2947 113),Z6825,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R (R Z4198 u20 20) u84 84),Z300,Z300⟩,⟨Z1370,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1370,Z1370⟩,⟨(R u48 Z2255 48),(R Z5841 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3113,(R Z6973 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),(R Z4797 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5276 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6248,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3265 63),Z7163,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4939 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5388 u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z6672,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,Z7626,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1236,Z1236⟩,⟨Z2122,(R Z5737 u106 106),Z2122,Z2122⟩,⟨Z2989,Z6862,Z2989,Z2989⟩⟩,⟨⟨(R u40 Z366 40),Z4382,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1397,(R (R Z5219 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2302,Z5966,Z2302,Z2302⟩,⟨(R u127 Z3154 127),(R Z7014 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4859,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2533 113),Z6302,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u112 112),Z7335,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4970 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z5436 u106 106),Z1912,Z1912⟩,⟨Z2778,(R Z6716 u70 70),Z2778,Z2778⟩,⟨Z3557,Z7666,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3842,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1280,(R Z5120 u106 106),Z1280,Z1280⟩,⟨Z2155,Z5767,Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R Z6886 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4746 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5238 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 Z2349 48),(R Z6040 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u94 Z3210 94),Z7056,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4887 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1783,(R Z5330 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6448,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,Z7422,Z3359,Z3359⟩⟩,⟨⟨Z963,(R Z5004 u76 76),Z963,Z963⟩,⟨Z1944,(R Z5552 u106 106),Z1944,Z1944⟩,⟨(R u63 Z2811 63),Z6740,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3618,(R Z7784 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7839,(R u65 Z20 65)⟩,⟨Z1075,(R (R Z5029 u76 76) u106 106),Z1075,Z1075⟩,⟨(R u40 Z2034 40),Z5630,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u88 Z2889 88),Z6806,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z256,Z3882,Z256,Z256⟩,⟨(R u94 Z1321 94),Z5171,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2242,(R Z5817 u106 106),Z2242,Z2242⟩,⟨Z3084,(R Z6937 u70 70),Z3084,Z3084⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4779 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1533 94),(R (R Z5262 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2394,Z6148,Z2394,Z2394⟩,⟨(R u127 Z3252 127),Z7117,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1825 40),(R Z5373 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,⟨Z3455,Z7569,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3758,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1181,(R Z5050 u76 76),Z1181,Z1181⟩,⟨Z2084,Z5722,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6848,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4214 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1377,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1377,Z1377⟩,⟨(R u48 Z2260 48),(R Z5850 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3120,(R (R Z6979 u70 70) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z568,Z4818,Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5280 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6264,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7167 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4944 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1880,(R Z5395 u86 86),Z1880,Z1880⟩,⟨Z2753,Z6682,Z2753,Z2753⟩,⟨Z3500,Z7632,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,(R (R Z5071 u20 20) u84 84),Z1242,Z1242⟩,⟨(R (R Z2133 u97 97) u106 106),Z5744,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2998,Z6872,Z2998,Z2998⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4686,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1404,(R (R Z5224 u20 20) u84 84),Z1404,Z1404⟩,⟨(R Z2319 u47 47),Z6000,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),(R Z7025 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4868,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u98 Z1750 98),(R (R Z5302 u20 20) u84 84),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6336,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3320,(R Z7340 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z4974 u76 76),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z1920 u97 97),(R Z5488 u106 106),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2787,(R Z6723 u70 70),Z2787,Z2787⟩,⟨Z3575,Z7678,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3849,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1286,Z5143,Z1286,Z1286⟩,⟨Z2191,Z5777,Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R Z6893 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R (R Z4751 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1468 u30 30),(R (R Z5244 u20 20) u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2354,(R Z6056 u70 70),Z2354,Z2354⟩,⟨(R u94 Z3216 94),Z7077,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4895,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1788,(R Z5337 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6474,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,Z7432,Z3376,Z3376⟩⟩,⟨⟨(R Z967 u84 84),(R Z5009 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1967 98),Z5563,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u63 Z2826 63),(R Z6745 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,Z7792,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7843 u116 116),(R u65 Z25 65)⟩,⟨(R u18 Z1095 18),(R Z5034 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5656 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2914 49),Z6813,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z264,(R (R Z3982 u20 20) u84 84),Z264,Z264⟩,⟨Z1330,(R Z5177 u106 106),Z1330,Z1330⟩,⟨Z2246,(R Z5822 u106 106),Z2246,Z2246⟩,⟨Z3091,(R (R Z6943 u70 70) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4787 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1542 94),(R (R Z5267 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2399 u106 106),(R Z6160 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3256 127),(R Z7149 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1835 40),(R Z5377 u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2717 49),(R Z6620 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3462,Z7576,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u88 Z1228 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2096,Z5727,Z2096,Z2096⟩,⟨Z2966,(R Z6853 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1387,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1387,Z1387⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5890,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3124,(R Z7005 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z585,Z4836,Z585,Z585⟩,⟨Z1606,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2521 49),Z6276,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3273 63),(R Z7171 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z4949 u76 76) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1896,(R (R Z5400 u86 86) u106 106),Z1896,Z1896⟩,⟨Z2767,(R Z6692 u116 116),Z2767,Z2767⟩,⟨Z3524,Z7656,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1262,(R Z5080 u86 86),Z1262,Z1262⟩,⟨Z2139,Z5753,Z2139,Z2139⟩,⟨Z3009,Z6876,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z415 1),(R Z4737 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1413,Z1413⟩,⟨Z2339,Z6013,Z2339,Z2339⟩,⟨Z3182,(R Z7029 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),(R Z4876 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R Z5310 u20 20) u84 84),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6416,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3325,Z7386,Z3325,Z3325⟩⟩,⟨⟨Z935,(R Z4983 u76 76),Z935,Z935⟩,⟨(R u40 Z1926 40),(R Z5514 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2796,(R (R Z6728 u70 70) u116 116),Z2796,Z2796⟩,⟨Z3589,(R Z7682 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3861,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1291,Z5149,Z1291,Z1291⟩,⟨(R Z2214 u47 47),Z5793,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3051 127),(R (R Z6898 u70 70) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z471,Z4763,Z471,Z471⟩,⟨(R u94 Z1478 94),(R (R Z5248 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2358,(R Z6082 u70 70),Z2358,Z2358⟩,⟨(R u94 Z3222 94),Z7095,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4905 u76 76) u86 86),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1798,(R Z5350 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2635 113),(R Z6484 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7466,Z3412,Z3412⟩⟩,⟨⟨Z1026,(R (R Z5014 u76 76) u106 106),Z1026,Z1026⟩,⟨(R u40 Z1983 40),(R Z5571 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2841 127),Z6775,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3651,(R Z7805 u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7816 u116 116),(R u1 Z4 1)⟩,⟨Z1063,(R Z5021 u76 76),Z1063,Z1063⟩,⟨(R Z2024 u104 104),Z5605,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z6784,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1303 18),(R Z5158 u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2229,(R Z5801 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6923 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z478,(R (R Z4772 u20 20) u84 84),Z478,Z478⟩,⟨(R u94 Z1483 94),(R (R Z5255 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 Z2363 48),(R Z6100 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3237 63),Z7109,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4918 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u97 97),(R Z5365 u86 86),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2664,Z6580,Z2664,Z2664⟩,⟨Z3433,Z7481,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3722,Z7848,(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 Z1156 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2046 40),(R Z5690 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2940 113),Z6821,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z271,(R (R (R Z4190 u20 20) u84 84) u86 86),Z271,Z271⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨Z2252,Z5836,Z2252,Z2252⟩,⟨Z3107,(R (R Z6968 u70 70) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4792 u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5272 u20 20) u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6242,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3261 127),(R Z7160 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u98 Z1848 98),(R (R Z5383 u86 86) u106 106),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2733 113),Z6660,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5063 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2108,(R Z5733 u106 106),Z2108,Z2108⟩,⟨Z2981,Z6859,Z2981,Z2981⟩⟩,⟨⟨Z349,(R (R Z4250 u20 20) u84 84),Z349,Z349⟩,⟨Z1393,(R (R Z5212 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2295,Z5957,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z7011 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4856,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2529 113),Z6288,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7320,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4967 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1905,(R Z5411 u86 86),Z1905,Z1905⟩,⟨Z2775,Z6712,Z2775,Z2775⟩,⟨Z3542,Z7663,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1273,Z5102,Z1273,Z1273⟩,⟨Z2148,Z5763,Z2148,Z2148⟩,⟨(R Z3016 u106 106),(R Z6881 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4743 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1433,(R (R Z5234 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R (R Z7034 u70 70) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,(R Z4883 u106 106),Z689,Z689⟩,⟨Z1765,(R Z5327 u86 86),Z1765,Z1765⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6440 u116 116),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3351,Z7397,Z3351,Z3351⟩⟩,⟨⟨Z960,(R Z4994 u76 76),Z960,Z960⟩,⟨(R u40 Z1938 40),Z5540,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2804 u86 86),Z6735,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3614,Z7687,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z7836,(R u1 Z12 1)⟩,⟨(R Z1071 u86 86),(R Z5026 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,Z5623,Z2029,Z2029⟩,⟨(R u40 Z2871 40),Z6789,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1317,(R Z5165 u106 106),Z1317,Z1317⟩,⟨Z2238,Z5810,Z2238,Z2238⟩,⟨Z3075,(R Z6930 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z491,(R (R Z4776 u20 20) u84 84),Z491,Z491⟩,⟨(R u94 Z1529 94),(R (R Z5259 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨(R u127 Z3249 127),Z7114,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u97 97),(R Z5370 u86 86),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2671 u20 20),(R Z6592 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3451,(R Z7486 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3739,(R Z7852 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1162 88),(R Z5046 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5710 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2952 113),(R Z6826 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4202 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1371,Z1371⟩,⟨Z2256,(R Z5844 u106 106),Z2256,Z2256⟩,⟨Z3116,(R Z6974 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z556 79),(R Z4798 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5277 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6258,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7164 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4941 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z5389 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6674,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z7629,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R (R Z5067 u20 20) u84 84),Z1238,Z1238⟩,⟨Z2125,Z5738,Z2125,Z2125⟩,⟨Z2990,Z6869,Z2990,Z2990⟩⟩,⟨⟨(R Z374 u24 24),Z4390,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1398,(R (R Z5220 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2312,Z5968,Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z7015 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4860,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6316,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨(R u18 Z882 18),(R Z4971 u76 76),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1913,(R Z5457 u106 106),Z1913,Z1913⟩,⟨Z2779,(R Z6718 u70 70),Z2779,Z2779⟩,⟨Z3560,Z7673,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z174,Z3843,Z174,Z174⟩,⟨Z1282,Z5140,Z1282,Z1282⟩,⟨(R Z2157 u34 34),(R Z5768 u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u63 Z3024 63),(R Z6888 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4748 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5239 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2350 48),(R Z6044 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u94 Z3212 94),Z7066,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4888 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1785,(R Z5331 u86 86),Z1785,Z1785⟩,⟨(R u49 Z2596 49),Z6460,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3372,Z7429,Z3372,Z3372⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5005 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1955 98),Z5556,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u63 Z2814 63),Z6742,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R Z7788 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R Z7840 u116 116),(R u65 Z21 65)⟩,⟨(R u18 Z1082 18),(R Z5030 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5636 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u88 Z2900 88),Z6809,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨Z1324,(R Z5173 u106 106),Z1324,Z1324⟩,⟨(R u48 Z2243 48),(R Z5818 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3085,(R Z6940 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4781 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),(R (R Z5263 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6150,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7142 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1826,(R Z5374 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2706 49),Z6610,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1216 88),(R Z5054 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2086,Z5723,Z2086,Z2086⟩,⟨(R u113 Z2958 113),Z6850,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4215 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1381,Z1381⟩,⟨(R u48 Z2261 48),(R Z5852 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3121 u116 116),(R Z6980 u70 70),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z579,(R Z4819 u106 106),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5282 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6270,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7168,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1887,(R Z5396 u86 86),Z1887,Z1887⟩,⟨Z2757,Z6684,Z2757,Z2757⟩,⟨Z3505,Z7652,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1257 u17 17),(R (R Z5072 u20 20) u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z2134 u97 97) u106 106),Z5750,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3002,Z6873,Z3002,Z3002⟩⟩,⟨⟨Z406,(R Z4733 u76 76),Z406,Z406⟩,⟨Z1406,(R (R Z5225 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2326,Z6008,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z7026 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4869 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u98 Z1751 98),(R (R Z5304 u20 20) u84 84),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2541,(R Z6340 u116 116),Z2541,Z2541⟩,⟨Z3321,Z7341,Z3321,Z3321⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4976 u76 76),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R Z1922 u97 97),Z5502,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2790,(R Z6725 u70 70),Z2790,Z2790⟩,⟨Z3577,(R Z7679 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3854,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1287,Z5145,Z1287,Z1287⟩,⟨Z2203,Z5787,Z2203,Z2203⟩,⟨(R u127 Z3045 127),(R Z6895 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z463,Z4754,Z463,Z463⟩,⟨(R Z1469 u30 30),(R (R Z5245 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2355,(R Z6068 u70 70),Z2355,Z2355⟩,⟨(R u94 Z3218 94),(R Z7079 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z709 94),Z4897,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1789,(R Z5339 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6476,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z7433,Z3378,Z3378⟩⟩,⟨⟨Z969,(R Z5010 u76 76),Z969,Z969⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5566 u106 106),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),Z6746,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,(R Z7794 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,Z7844,(R u65 Z26 65)⟩,⟨Z1129,(R Z5035 u76 76),Z1129,Z1129⟩,⟨(R u40 Z2040 40),Z5660,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2920 49),Z6814,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z267,(R (R (R Z4054 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R u94 Z1333 94),Z5178,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2247 48),Z5825,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3094,(R Z6945 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z512,(R Z4788 u86 86),Z512,Z512⟩,⟨(R u94 Z1545 94),(R (R Z5268 u20 20) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6164,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),Z7150,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1836 40),(R Z5379 u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2719 49),Z6624,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,Z7577,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5059 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2102,Z5729,Z2102,Z2102⟩,⟨Z2968,Z6854,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4230 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5918,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3127 63),(R (R Z7006 u70 70) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z587,Z4837,Z587,Z587⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5287 u20 20) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6278,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7172,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4950 u76 76) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1897,(R (R Z5401 u86 86) u106 106),Z1897,Z1897⟩,⟨Z2768,Z6696,Z2768,Z2768⟩,⟨Z3525,(R Z7657 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3816,Z146,Z146⟩,⟨Z1264,(R (R Z5081 u86 86) u106 106),Z1264,Z1264⟩,⟨Z2140,(R Z5754 u106 106),Z2140,Z2140⟩,⟨(R Z3012 u106 106),Z6877,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4738 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1420 u20 20),(R (R Z5229 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2340,Z6016,Z2340,Z2340⟩,⟨Z3188,(R Z7030 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z669,Z4877,Z669,Z669⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z5311 u20 20) u84 84),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u49 Z2546 49),Z6420,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7388,Z3326,Z3326⟩⟩,⟨⟨Z936,(R (R Z4984 u76 76) u106 106),Z936,Z936⟩,⟨(R u40 Z1927 40),Z5518,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2800,(R Z6729 u70 70),Z2800,Z2800⟩,⟨Z3591,Z7683,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u18 Z1296 18),Z5152,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2217,Z5794,Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6899 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z472,Z4765,Z472,Z472⟩,⟨(R u94 Z1479 94),(R (R Z5250 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 Z2359 48),(R Z6084 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u94 Z3223 94),Z7102,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4910 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R Z5352 u86 86),Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6486,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z7476 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z1037,(R Z5015 u76 76),Z1037,Z1037⟩,⟨(R u40 Z1984 40),Z5580,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2846 127),Z6777,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,(R Z7809 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7833,(R u1 Z7 1)⟩,⟨Z1064,(R (R Z5022 u76 76) u106 106),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z5606,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,Z6785,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨Z2230,Z5804,Z2230,Z2230⟩,⟨Z3068,(R Z6926 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z480,(R (R Z4773 u20 20) u84 84),Z480,Z480⟩,⟨Z1492,(R (R Z5256 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u48 Z2364 48),Z6106,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3238 63),Z7110,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4919 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1813 u97 97),(R (R Z5366 u86 86) u106 106),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2668,Z6582,Z2668,Z2668⟩,⟨Z3434,Z7482,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7849 u116 116),Z35⟩,⟨(R u88 Z1158 88),(R Z5042 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5691 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2943 113),Z6823,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z272,(R (R (R Z4191 u20 20) u84 84) u86 86),Z272,Z272⟩,⟨Z1366,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1366,Z1366⟩,⟨(R u48 Z2253 48),(R Z5838 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,(R Z6969 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),(R Z4793 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5274 u20 20) u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6244,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3263 127),Z7161,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1853,(R Z5384 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2738 113),(R Z6664 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7624 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z113,Z3771,Z113,Z113⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5064 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2109,(R Z5735 u106 106),Z2109,Z2109⟩,⟨Z2984,(R Z6860 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z353,(R Z4259 u86 86),Z353,Z353⟩,⟨Z1394,(R (R Z5214 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2300,Z5958,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z7012 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4857,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2530 113),Z6290,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7331,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4968 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,(R Z5417 u86 86),Z1906,Z1906⟩,⟨Z2776,(R Z6713 u70 70),Z2776,Z2776⟩,⟨Z3553,(R Z7664 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1274,Z5112,Z1274,Z1274⟩,⟨Z2149,Z5765,Z2149,Z2149⟩,⟨(R Z3017 u106 106),(R Z6882 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4744 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5236 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2347,(R Z6032 u70 70),Z2347,Z2347⟩,⟨(R Z3203 u30 30),(R (R Z7035 u70 70) u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4884 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1774,(R Z5328 u86 86),Z1774,Z1774⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6444,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3352,Z7411,Z3352,Z3352⟩⟩,⟨⟨Z961,(R Z4999 u76 76),Z961,Z961⟩,⟨(R u40 Z1939 40),Z5543,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2805 u86 86),Z6736,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3615,Z7774,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3697,(R Z7837 u116 116),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1072 u86 86),(R Z5027 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5625 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2876 40),Z6791,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1318,Z5167,Z1318,Z1318⟩,⟨Z2240,Z5814,Z2240,Z2240⟩,⟨Z3080,(R Z6931 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z502,(R (R (R Z4777 u20 20) u84 84) u106 106),Z502,Z502⟩,⟨(R u94 Z1530 94),(R (R Z5260 u20 20) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2383,Z6136,Z2383,Z2383⟩,⟨(R u127 Z3250 127),(R Z7115 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,(R Z5371 u86 86),Z1818,Z1818⟩,⟨(R Z2672 u20 20),Z6596,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3452,(R Z7487 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,(R Z5048 u76 76),Z1168,Z1168⟩,⟨(R u40 Z2053 40),Z5714,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4206 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1375,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2258,(R Z5845 u106 106),Z2258,Z2258⟩,⟨(R Z3118 u116 116),(R Z6977 u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4813,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5278 u20 20) u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6260,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7165,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4942 u76 76) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,(R (R Z5390 u86 86) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2745 113),Z6676,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z7630 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1239,(R (R Z5068 u20 20) u84 84),Z1239,Z1239⟩,⟨(R (R Z2130 u97 97) u106 106),Z5740,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2992,Z6870,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z385 88),Z4558,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R (R Z5222 u20 20) u84 84),Z1400,Z1400⟩,⟨(R Z2317 u47 47),Z5982,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3163 127),(R Z7023 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4863,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5300 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6330,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7338,Z3318,Z3318⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R Z4972 u76 76) u106 106),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R Z1918 u97 97),Z5462,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2781,(R Z6719 u70 70),Z2781,Z2781⟩,⟨Z3561,Z7674,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z180,Z3847,Z180,Z180⟩,⟨Z1283,(R Z5141 u106 106),Z1283,Z1283⟩,⟨(R Z2162 u34 34),(R Z5771 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u63 Z3025 63),(R Z6889 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4749 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 Z2351 48),(R Z6052 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u94 Z3213 94),Z7067,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4892,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1786,(R (R Z5333 u86 86) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6464,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3373,Z7430,Z3373,Z3373⟩⟩,⟨⟨(R Z965 u84 84),(R Z5006 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u98 Z1956 98),(R Z5559 u106 106),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u63 Z2815 63),Z6743,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,Z7789,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R Z7841 u116 116),(R u65 Z22 65)⟩,⟨(R u18 Z1083 18),(R Z5031 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 Z2037 40),Z5650,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6810,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,⟨(R u94 Z1326 94),(R Z5175 u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2244,(R Z5820 u106 106),Z2244,Z2244⟩,⟨Z3086,(R Z6941 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4782 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1538 94),(R (R Z5265 u20 20) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6152,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7143,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,(R (R Z5375 u86 86) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2707 49),Z6612,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3760,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u88 Z1217 88),(R Z5055 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2093,(R Z5725 u106 106),Z2093,Z2093⟩,⟨Z2961,Z6851,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4218 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1382,Z1382⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨(R Z3122 u116 116),(R Z6981 u70 70),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z580,Z4823,Z580,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5283 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2516 49),Z6272,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z7169,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4946 u76 76) u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1893,(R (R Z5397 u86 86) u106 106),Z1893,Z1893⟩,⟨Z2762,Z6686,Z2762,Z2762⟩,⟨Z3506,Z7654,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u17 17),(R Z5074 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2135 u97 97),Z5751,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3004,Z6874,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1407,(R (R Z5226 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2328,Z6010,Z2328,Z2328⟩,⟨Z3175,(R Z7027 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4870,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u98 Z1754 98),(R (R Z5305 u20 20) u84 84),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2542 49),Z6344,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,Z7342,Z3322,Z3322⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4977 u76 76),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1923 u97 97),Z5509,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2791,(R Z6726 u70 70),Z2791,Z2791⟩,⟨Z3578,Z7680,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3858,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1288,Z5146,Z1288,Z1288⟩,⟨Z2204,(R Z5789 u106 106),Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z6896 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z465,Z4760,Z465,Z465⟩,⟨(R Z1470 u30 30),(R (R Z5246 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2356,(R Z6072 u70 70),Z2356,Z2356⟩,⟨(R u94 Z3219 94),Z7080,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4902,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1796,(R Z5341 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2633 113),Z6480,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩,⟨⟨Z1023,(R Z5011 u76 76),Z1023,Z1023⟩,⟨Z1977,(R Z5567 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6747,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3647,(R Z7795 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7845,(R u65 Z28 65)⟩,⟨(R Z1151 u24 24),(R (R Z5037 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5661,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2921 49),Z6816,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z268,(R Z4098 u76 76),Z268,Z268⟩,⟨(R Z1338 u82 82),Z5184,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 Z2248 48),Z5829,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3096,(R Z6959 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z518 15),(R Z4789 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5269 u20 20) u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z7151,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1837 40),(R Z5380 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2727 113),Z6628,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7603,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5060 u20 20) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2104,Z5730,Z2104,Z2104⟩,⟨Z2977,Z6855,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4234 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u106 106),Z5922,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z7007 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z588,Z4841,Z588,Z588⟩,⟨(R Z1629 u30 30),(R (R Z5289 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7295,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4951 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R (R Z5402 u86 86) u106 106),Z1899,Z1899⟩,⟨Z2769,Z6700,Z2769,Z2769⟩,⟨Z3536,Z7658,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z150,Z3817,Z150,Z150⟩,⟨Z1265,(R Z5083 u86 86),Z1265,Z1265⟩,⟨Z2142,Z5758,Z2142,Z2142⟩,⟨Z3013,(R Z6878 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z434 65),(R Z4740 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R (R Z5230 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2342,(R Z6020 u116 116),Z2342,Z2342⟩,⟨Z3194,(R (R Z7031 u70 70) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4878,Z671,Z671⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5312 u20 20) u84 84),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6430,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3327,Z7390,Z3327,Z3327⟩⟩,⟨⟨Z937,(R Z4985 u76 76),Z937,Z937⟩,⟨(R u40 Z1928 40),Z5519,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2801 u86 86),(R Z6730 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,Z7684,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1297 18),Z5154,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2218,(R Z5797 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z6900 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z473,(R (R (R Z4768 u20 20) u84 84) u86 86),Z473,Z473⟩,⟨(R u94 Z1480 94),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 Z2360 48),(R Z6088 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3224,(R Z7104 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z727 15),(R Z4913 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,(R (R Z5356 u86 86) u106 106),Z1800,Z1800⟩,⟨(R Z2645 u116 116),Z6488,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3418,Z7477,Z3418,Z3418⟩⟩,⟨⟨Z1038,(R Z5018 u76 76),Z1038,Z1038⟩,⟨Z1993,Z5599,Z1993,Z1993⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3663,Z7810,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R Z7834 u116 116),(R u1 Z8 1)⟩,⟨Z1065,(R Z5023 u76 76),Z1065,Z1065⟩,⟨(R Z2027 u104 104),Z5607,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z6787,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1308 18),Z5160,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨Z3071,(R Z6927 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z483,(R (R Z4774 u20 20) u84 84),Z483,Z483⟩,⟨Z1499,(R (R Z5257 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2365,Z6108,Z2365,Z2365⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7112,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4920 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1814 u97 97),(R Z5367 u86 86),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2669 u20 20),Z6584,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3437,(R Z7483 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7850 u116 116),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R Z5044 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5708,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2946 113),Z6824,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z273,(R (R Z4194 u20 20) u84 84),Z273,Z273⟩,⟨Z1369,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1369,Z1369⟩,⟨(R u48 Z2254 48),(R Z5840 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3110,(R Z6970 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4796 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5275 u20 20) u84 84),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6246,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩,⟨⟨Z758,(R (R Z4938 u76 76) u86 86),Z758,Z758⟩,⟨(R u98 Z1859 98),(R Z5387 u86 86),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2739 113),Z6668,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7625,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,(R (R Z5065 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2121,(R Z5736 u106 106),Z2121,Z2121⟩,⟨Z2987,Z6861,Z2987,Z2987⟩⟩,⟨⟨(R u40 Z360 40),(R Z4279 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1395,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨Z2301,Z5960,Z2301,Z2301⟩,⟨(R u127 Z3153 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4858,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2531 113),Z6292,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7334,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4969 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1907,Z5418,Z1907,Z1907⟩,⟨Z2777,(R Z6715 u70 70),Z2777,Z2777⟩,⟨Z3555,Z7665,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3832,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1277,Z5116,Z1277,Z1277⟩,⟨Z2152,Z5766,Z2152,Z2152⟩,⟨Z3018,Z6883,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4745 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1443 u76 76),(R (R Z5237 u20 20) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2348,(R Z6038 u70 70),Z2348,Z2348⟩,⟨Z3208,(R Z7036 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R Z694 u30 30),(R Z4886 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1782,(R Z5329 u86 86),Z1782,Z1782⟩,⟨Z2594,Z6446,Z2594,Z2594⟩,⟨Z3357,Z7421,Z3357,Z3357⟩⟩,⟨⟨Z962,(R Z5000 u76 76),Z962,Z962⟩,⟨(R u40 Z1940 40),Z5548,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2806,Z6739,Z2806,Z2806⟩,⟨Z3616,Z7775,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z7838,(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),(R Z5028 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2033 40),Z5627,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2881 u24 24),Z6792,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z244 u70 70),Z3881,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u94 Z1320 94),Z5169,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2241,Z5815,Z2241,Z2241⟩,⟨Z3082,(R Z6934 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4778 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1532 94),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7116,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1824 40),(R Z5372 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2673 u20 20),Z6600,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3454,Z7488,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3756,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1171,(R Z5049 u76 76),Z1171,Z1171⟩,⟨Z2083,Z5717,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6828,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4210 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1376,Z1376⟩,⟨(R u48 Z2259 48),(R Z5846 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3119 u116 116),(R Z6978 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),Z4816,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5279 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6262,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z7166,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4943 u76 76) u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1874,(R Z5394 u86 86),Z1874,Z1874⟩,⟨Z2750,(R Z6680 u116 116),Z2750,Z2750⟩,⟨Z3498,(R Z7631 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1241,(R (R Z5070 u20 20) u84 84),Z1241,Z1241⟩,⟨(R (R Z2131 u97 97) u106 106),Z5742,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2995,(R Z6871 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u88 Z396 88),Z4578,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1401,(R (R Z5223 u20 20) u84 84),Z1401,Z1401⟩,⟨(R Z2318 u47 47),Z5996,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R (R Z7024 u70 70) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4865,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5301 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6332,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z7339,Z3319,Z3319⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z4973 u76 76),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R Z1919 u97 97),Z5463,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2782,(R Z6722 u70 70),Z2782,Z2782⟩,⟨Z3572,(R Z7675 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3848,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1285,Z5142,Z1285,Z1285⟩,⟨Z2189,(R Z5772 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z6892 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,(R Z4750 u76 76),Z455,Z455⟩,⟨Z1447,(R (R Z5241 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u48 Z2352 48),(R Z6054 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3214,Z7070,Z3214,Z3214⟩⟩,⟨⟨(R u94 Z703 94),Z4893,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1787,(R Z5335 u86 86),Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6472,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z7431 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z966 u84 84),(R Z5007 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1958,Z5561,Z1958,Z1958⟩,⟨(R u63 Z2824 63),Z6744,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3642,Z7790,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7842,(R u65 Z24 65)⟩,⟨Z1086,(R Z5033 u76 76),Z1086,Z1086⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5655,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2912,Z6812,Z2912,Z2912⟩⟩,⟨⟨Z263,Z3886,Z263,Z263⟩,⟨(R u94 Z1327 94),(R Z5176 u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2245,(R Z5821 u106 106),Z2245,Z2245⟩,⟨Z3087,(R Z6942 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4783 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1539 94),(R (R Z5266 u20 20) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6156,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7144,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,(R Z5376 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2712 49),Z6616,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3460,(R Z7575 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3761,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 Z1218 88),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2095,Z5726,Z2095,Z2095⟩,⟨Z2965,Z6852,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4222 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1383,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u112 112),Z5856,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3123 u116 116),(R Z7004 u70 70),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z581,Z4827,Z581,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5284 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6274,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7170 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4947 u76 76) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R (R Z5398 u86 86) u106 106),Z1894,Z1894⟩,⟨Z2766,Z6688,Z2766,Z2766⟩,⟨Z3517,Z7655,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u17 17),(R Z5077 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2137,Z5752,Z2137,Z2137⟩,⟨Z3006,(R Z6875 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4735 u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R (R Z5227 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨Z3177,(R (R Z7028 u70 70) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4873,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u98 Z1757 98),(R (R Z5306 u20 20) u84 84),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2543 49),Z6404,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z7368,Z3324,Z3324⟩⟩,⟨⟨Z917,(R Z4980 u76 76),Z917,Z917⟩,⟨Z1924,Z5510,Z1924,Z1924⟩,⟨Z2793,(R Z6727 u70 70),Z2793,Z2793⟩,⟨Z3585,Z7681,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3860,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u18 Z1290 18),Z5147,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2212 u47 47),Z5790,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3050 127),(R Z6897 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z469,(R Z4761 u106 106),Z469,Z469⟩,⟨(R Z1471 u30 30),(R (R Z5247 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2357,(R Z6080 u70 70),Z2357,Z2357⟩,⟨(R u94 Z3221 94),Z7081,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1797,(R (R Z5345 u86 86) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2634 113),(R Z6482 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7459,Z3395,Z3395⟩⟩,⟨⟨Z1025,(R Z5013 u76 76),Z1025,Z1025⟩,⟨(R u40 Z1978 40),(R Z5569 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2840 127),Z6773,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3649,Z7796,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7846 u116 116),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R (R Z5039 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5680 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u49 Z2929 49),Z6817,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z269,(R Z4114 u76 76),Z269,Z269⟩,⟨Z1341,Z5185,Z1341,Z1341⟩,⟨(R u48 Z2249 48),Z5831,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3100,(R Z6962 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z519 15),(R Z4790 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6234,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7158,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1838,(R Z5381 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2731 113),Z6654,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5061 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2105,Z5731,Z2105,Z2105⟩,⟨Z2978,Z6857,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4242 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u112 112),Z5938,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3138 63),(R Z7008 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z590,Z4851,Z590,Z590⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5290 u20 20) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2526 113),(R Z6282 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7298,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4955 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1900,(R Z5406 u86 86),Z1900,Z1900⟩,⟨Z2773,(R Z6704 u116 116),Z2773,Z2773⟩,⟨Z3538,Z7659,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z1268,(R Z5087 u86 86),Z1268,Z1268⟩,⟨Z2143,Z5760,Z2143,Z2143⟩,⟨(R Z3014 u106 106),Z6879,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4741 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,(R (R Z5232 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2343,Z6024,Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z7032 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z676,Z4880,Z676,Z676⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z5313 u86 86),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6432,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3328,(R Z7395 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z4988 u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1933,Z5536,Z1933,Z1933⟩,⟨(R Z2802 u86 86),Z6732,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3596,(R Z7685 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,Z5156,Z1298,Z1298⟩,⟨Z2223,(R Z5799 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z6917 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z474,(R (R Z4770 u20 20) u84 84),Z474,Z474⟩,⟨(R u94 Z1481 94),(R (R Z5252 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u48 Z2361 48),(R (R Z6092 u70 70) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3232 63),Z7105,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4914 u76 76) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1801,(R Z5363 u86 86),Z1801,Z1801⟩,⟨Z2652,Z6490,Z2652,Z2652⟩,⟨Z3420,Z7479,Z3420,Z3420⟩⟩,⟨⟨(R Z1046 u17 17),(R Z5019 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2015,Z5600,Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6780,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7811,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37615 ok37615)
