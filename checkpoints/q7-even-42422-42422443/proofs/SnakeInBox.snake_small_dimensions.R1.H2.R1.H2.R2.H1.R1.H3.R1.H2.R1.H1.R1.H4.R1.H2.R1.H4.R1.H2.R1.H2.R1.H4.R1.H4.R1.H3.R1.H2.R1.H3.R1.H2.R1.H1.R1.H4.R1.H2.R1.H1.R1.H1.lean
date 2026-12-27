import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s28184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598160438) (lf 57349) (lf 57349)) (node (lf 102816082649227) (lf 16643981390) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 909801896485879816) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 7231925408891845099558) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403029131) (lf 864793387331960848) (lf 10403029131) (lf 10403029131)) (node (lf 101167217918100) (lf 1004423672578670604) (lf 101167217918100) (lf 101167217918100)) (node (lf 106994141370981130044981282) (lf 666609714691473420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 882806686598266936) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 783712102706954268) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311917) (lf 1004411579963850794) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906726059) (lf 990873288056274964) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 9003002008747719229510) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 12215287862) (lf 1319063) (lf 1319063)) (node (lf 15637979273) (lf 1099000917913403462) (lf 15637979273) (lf 15637979273)) (node (lf 139104664576181) (lf 828755793682972708) (lf 139104664576181) (lf 139104664576181)) (lf 3473785))) (node (node (node (lf 1204363) (lf 117660831105102) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1135043453861691504) (lf 59926403915789) (lf 59926403915789)) (node (lf 16644776150) (lf 765686707470549000) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672121417788) (lf 8560172046994641551398) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11610988677) (lf 16912449552) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 909808494965243924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 1044912086343516172) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 8560199078488010473528) (lf 3326229) (lf 3326229))) (node (node (lf 10330428900450345582600) (lf 864776895999770652) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705601592) (lf 1004410481391730744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104127590573) (lf 7231925398996240449556) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195211) (lf 1099008065946943596) (lf 3195211) (lf 3195211))) (node (node (lf 4362346521) (lf 14631207002) (lf 4362346521) (lf 4362346521)) (node (lf 1810635) (lf 1062972121699680338) (lf 1810635) (lf 1810635)) (node (lf 7986667575) (lf 1062947375842476068) (lf 7986667575) (lf 7986667575)) (lf 107212852920336))) (node (node (node (lf 9463472261) (lf 1335408) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 1004410478170505224) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029675210) (lf 882780298319200264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 8707691958588081111082) (lf 909407) (lf 909407))) (node (node (lf 1224996691971768328) (lf 12080283672) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8120705081) (lf 14965768228) (lf 8120705081) (lf 8120705081)) (node (lf 16443547845) (lf 9002812825677532119052) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1062957271447273532) (lf 3227941) (lf 3227941))) (node (node (lf 51131384602653) (lf 138548935098396) (lf 51131384602653) (lf 51131384602653)) (node (lf 1613893) (lf 122610311200828) (lf 1613893) (lf 1613893)) (node (lf 1657386792662171752) (lf 972885281584218132) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359067)) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 1062977070374420584) (lf 14832672909) (lf 14832672909)) (node (lf 13872528070710259417144) (lf 127550328635428) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13087146008))) (node (node (node (lf 13355786375) (lf 10469212176) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 666609717040283660) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103053766813) (lf 7748542312855034740744) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 828760191998033970) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 46730922074131) (lf 639000) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550600218) (lf 134155384815652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 9002893890470824935436) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 972888583340376132) (lf 3227955) (lf 3227955))) (node (node (lf 720662262378037388) (lf 117659287601196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430036103) (lf 1044957722250641476) (lf 14430036103) (lf 14430036103)) (node (lf 16577880275) (lf 8560280123490093989908) (lf 16577880275) (lf 16577880275)) (lf 3178861)) (node (node (lf 7046897673) (lf 12885540928) (lf 7046897673) (lf 7046897673)) (node (lf 102158438020456222074355730) (lf 6124985639985762959368) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136904835801273) (lf 1098993765584617508) (lf 136904835801273) (lf 136904835801273)) (lf 878301994572759086)))) (node (node (node (node (lf 90119) (lf 13087719478) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 1135026961187029076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12618104422856248672278) (lf 1044909887320260616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 972878685722312742) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476885643) (lf 105558753935376) (lf 11476885643) (lf 11476885643)) (node (lf 134152768102548) (lf 1098955282677751820) (lf 134152768102548) (lf 134152768102548)) (node (lf 1876163) (lf 8559955859918876213260) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 990893079265771576) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 98966516170780) (lf 12282159251) (lf 12282159251)) (node (lf 11658900736126696767532) (lf 1004410480989077554) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16846250155) (lf 747678906030800916) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 9003074068540780544074) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 12483723322) (lf 1269903) (lf 1269903)) (node (lf 15638143113) (lf 990902975072010314) (lf 15638143113) (lf 15638143113)) (node (lf 139104664461493) (lf 945849385739436068) (lf 139104664461493) (lf 139104664461493)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 136352529055822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 630578720997998600) (lf 15906218155) (lf 15906218155)) (node (lf 67626206978123) (lf 8707628889501600137224) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719069) (lf 9002956955159259398182) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5301739535) (lf 85767544340504) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 122610043224084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 7231871351402665394188) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 990910677626093624) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 10469621788) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 118759604609080) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 8117396136133673811988) (lf 1957999) (lf 1957999)) (lf 3342667)) (node (node (lf 1335331) (lf 7084387493895012302902) (lf 1335331) (lf 1335331)) (node (lf 15906463941) (lf 127557845188703) (lf 15906463941) (lf 15906463941)) (node (lf 16712130743) (lf 909828284765110308) (lf 16712130743) (lf 16712130743)) (lf 1335312))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1004413776705437704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 118756383096840) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 990885382684377130) (lf 2105583) (lf 2105583))) (node (node (lf 3422773267) (lf 864791188308672536) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297269) (lf 122608834625572) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 1044950569250865212) (lf 3424553) (lf 3424553))) (node (node (lf 51131384569869) (lf 864790096044884012) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 129757338239036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990771) (lf 9002893894868871446548) (lf 1990771) (lf 1990771)) (lf 3539291)) (node (node (lf 1035923583015338118) (lf 9150449853951027707962) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 5460866824533992112136) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775456473) (lf 909834881834975268) (lf 136905775456473) (lf 136905775456473)) (lf 878301993364799516))) (node (node (node (lf 13355901063) (lf 11543085072) (lf 13355901063) (lf 13355901063)) (node (lf 133603213615283) (lf 1004393985764278284) (lf 133603213615283) (lf 133603213615283)) (node (lf 778331) (lf 9002956938666584981512) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 1044932977064640562) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981044251920580612) (lf 14362001432) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260044443) (lf 1004403883113906214) (lf 138001260044443) (lf 138001260044443)) (node (lf 16712016103) (lf 1062968268711362572) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 8560235113882099269700) (lf 3424567) (lf 3424567))) (node (node (lf 990878240020267148) (lf 138550008840236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564253893) (lf 909835982755938374) (lf 14564253893) (lf 14564253893)) (node (lf 16309182643) (lf 9003074038853966594068) (lf 16309182643) (lf 16309182643)) (lf 3285391)) (node (node (lf 1333122668064702472) (lf 117660629778496) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 981902380672499858) (lf 7453151213295266594824) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9187586568371679461560) (lf 134154915053604) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 13087653934)))) (node (node (node (node (lf 1138821) (lf 107214866595898) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 119861129461846) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164807) (lf 6789149491433807593480) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889492573) (lf 9002839861568947552294) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1155085) (lf 638992) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 1004396185324437524) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892547) (lf 765688905285795852) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 972885284000137272) (lf 3408145) (lf 3408145))) (node (node (lf 14429905047) (lf 819740899725983772) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 122610043469874) (lf 516151) (lf 516151)) (node (lf 68727060930605) (lf 972868788909555732) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 8560280157574954451026) (lf 3260741) (lf 3260741))) (node (node (lf 1826967) (lf 1116998272784728128) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 1062960569982378058) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117027414004498612) (lf 1062942977795899428) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 688163) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 122604673597448) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 828737102253850632) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 8560280133385698639910) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5301985295) (lf 98967589584920) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 1062972117538930708) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 6789167508031340363788) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 10469670940) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 1062972119954849848) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 882786895388966932) (lf 7449927727) (lf 7449927727)) (lf 3195219)) (node (node (lf 417827) (lf 9150449851752004452406) (lf 417827) (lf 417827)) (node (lf 15906463885) (lf 134155385634932) (lf 15906463885) (lf 15906463885)) (node (lf 16577781943) (lf 1044936275599491108) (lf 16577781943) (lf 16577781943)) (lf 107213926793240))) (node (node (node (lf 2617319431) (lf 1135043458626453624) (lf 2617319431) (lf 2617319431)) (node (lf 1425580) (lf 990866691188293640) (lf 1425580) (lf 1425580)) (node (lf 68725718605853) (lf 1098953083654209544) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 8560172049193664806954) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 1135007169977434136) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 14496292900) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15638257863) (lf 990868890009960460) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 129756868476988) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736230924) (lf 100067101294636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 909834883244310596) (lf 1630279) (lf 1630279)) (node (lf 7986896979) (lf 8117513229723985657876) (lf 7986896979) (lf 7986896979)) (lf 3318163)) (node (node (lf 2617548809) (lf 1135009369000935482) (lf 2617548809) (lf 2617548809)) (node (lf 1728595) (lf 6789032397843495747592) (lf 1728595) (lf 1728595)) (node (lf 141303956283609) (lf 1044942872669356068) (lf 141303956283609) (lf 141303956283609)) (lf 107212853608476))) (node (node (node (lf 1677860873) (lf 100067638165520) (lf 1677860873) (lf 1677860873)) (node (lf 8929061901273753084066) (lf 891789698409218060) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827031) (lf 1098997065461956616) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 8560172053591711318066) (lf 17249050873) (lf 17249050873))) (node (node (lf 99516339626117) (lf 16643981336) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 1004413778718703654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315742795) (lf 9003074034455920082956) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1044953873959944260) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 102266258800686) (lf 270351) (lf 270351)) (node (lf 15638143175) (lf 122610043633734) (lf 15638143175) (lf 15638143175)) (node (lf 112434676557187077582389332) (lf 91263491948580) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3482023)) (node (node (lf 90068884532267570048622626) (lf 138551351017536) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132995625029) (lf 8559955857719852957704) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 1062977062656868388) (lf 8389615707) (lf 8389615707)) (lf 13087703124)))) (node (node (node (node (lf 1138823) (lf 1135014320964337722) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 138553095848026) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571222) (lf 8117315064743311228936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 1062940778772791334) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537246859) (lf 138546787287056) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 882786897200971796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 891789696731217932) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 972886383511781432) (lf 3522833) (lf 3522833))) (node (node (lf 10330320810210796666888) (lf 837755298235498524) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564855) (lf 1098983324385181746) (lf 1564855) (lf 1564855)) (node (lf 16980484331) (lf 765693304540315668) (lf 16980484331) (lf 16980484331)) (node (lf 3211591) (lf 1062970472834891868) (lf 3211591) (lf 3211591))) (node (node (lf 2214830105) (lf 1474644) (lf 2214830105) (lf 2214830105)) (node (lf 15772377291) (lf 118761349439570) (lf 15772377291) (lf 15772377291)) (node (lf 8121147479) (lf 882803388063301668) (lf 8121147479) (lf 8121147479)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 74771019038728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733373595) (lf 8117396129536604045320) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 9002812842170206535722) (lf 1056879) (lf 1056879))) (node (node (lf 10035172900632860393480) (lf 1135001672419213336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825655833) (lf 122606955348004) (lf 3825655833) (lf 3825655833)) (node (lf 16443580645) (lf 972870987395973132) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 945863679390810172) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 117658213859356) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 122609103093820) (lf 1614019) (lf 1614019)) (node (lf 131407344877742) (lf 1098959680723976212) (lf 131407344877742) (lf 131407344877742)) (lf 3359063)) (node (node (lf 10773348923200854310916) (lf 12214501430) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1941725) (lf 1062972122370768988) (lf 1941725) (lf 1941725)) (node (lf 66528440393833) (lf 111055640952868) (lf 66528440393833) (lf 66528440393833)) (lf 5637431320))) (node (node (node (lf 4765048839) (lf 98966515712016) (lf 4765048839) (lf 4765048839)) (node (lf 32439284424723) (lf 1062924286098661384) (lf 32439284424723) (lf 32439284424723)) (node (lf 1567320846287716380) (lf 8117450172732132589576) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2023647) (lf 990910676686569514) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 1135009369000722456) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 127558314950692) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 7748515293456293724172) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 1062977062656868412) (lf 3359023) (lf 3359023))) (node (node (lf 88521223348365) (lf 963864884029325356) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 122610043617348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577896691) (lf 990910675210174484) (lf 16577896691) (lf 16577896691)) (lf 3309923)) (node (node (lf 7046750217) (lf 136351925076026) (lf 7046750217) (lf 7046750217)) (node (lf 50033618214931) (lf 8117197971152999383048) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641107641) (lf 990902974870536228) (lf 136905641107641) (lf 136905641107641)) (lf 981891932693938220))) (node (node (node (lf 5033271307) (lf 138550545711120) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740181) (lf 1004418175020449804) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 9003056017858387312648) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 990910677223440434) (lf 3162371) (lf 3162371))) (node (node (lf 98966046916740) (lf 774704903452196892) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064438813) (lf 1044957720237375526) (lf 33539064438813) (lf 33539064438813)) (node (lf 109412288176133265261412394) (lf 81367887282196) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3277117) (lf 9003002007648207601732) (lf 3277117) (lf 3277117))) (node (node (lf 188431) (lf 11677859886) (lf 188431) (lf 188431)) (node (lf 1908933) (lf 1044957722384859206) (lf 1908933) (lf 1908933)) (node (lf 13724936101522781798484) (lf 990883183660941348) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3309941)) (node (node (lf 96218878664843) (lf 688206) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 801715503818375176) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 7231889380094826070054) (lf 16980599019) (lf 16980599019)) (lf 138550546030716))))) (node (node (node (node (node (lf 90117) (lf 107214598209590) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 16912449614) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 945830694041714696) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 9002812839971183280166) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476770955) (lf 102260219002896) (lf 11476770955) (lf 11476770955)) (node (lf 134152768102578) (lf 1044912086343999500) (lf 134152768102578) (lf 134152768102578)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 909828284765143096) (lf 3318163) (lf 3318163))) (node (node (lf 5838675991) (lf 95667980976156) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 1004418177033715754) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 1044916484390027284) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 9003074066341757288518) (lf 3440961) (lf 3440961))) (node (node (lf 1319055) (lf 1116992775226589238) (lf 1319055) (lf 1319055)) (node (lf 1908953) (lf 1004418179181199434) (lf 1908953) (lf 1908953)) (node (lf 139104933028069) (lf 93462515236900) (lf 139104933028069) (lf 139104933028069)) (lf 3506553))) (node (node (node (lf 1597579) (lf 1335374) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 122605479125012) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 7231889363602151653384) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 8707745999584586399782) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11611119757) (lf 98966515712024) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669479) (lf 1004413777510744084) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 1062926485121433612) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 9002920936257845018680) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 1004411580903374904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676909) (lf 828743699323617300) (lf 15906676909) (lf 15906676909)) (node (lf 3244363) (lf 9003056064037875679324) (lf 3244363) (lf 3244363))) (node (node (lf 4362346513) (lf 1474672) (lf 4362346513) (lf 4362346513)) (node (lf 1941707) (lf 1099000918718709842) (lf 1941707) (lf 1941707)) (node (lf 16712130803) (lf 1098976173398310948) (lf 16712130803) (lf 16712130803)) (lf 12080930832))) (node (node (node (lf 10000343173) (lf 1597552) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 891787499385962504) (lf 16040452263) (lf 16040452263)) (node (lf 8191345281055680184474) (lf 891787497708158984) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 9002839863767970807850) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 1474584) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 107758515421220) (lf 66524816023577) (lf 66524816023577)) (node (lf 1099008067021611204) (lf 828739301277106188) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 1098986069003108412) (lf 3260709) (lf 3260709))) (node (node (lf 33537050976269) (lf 1134992876326748188) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 127550328660028) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1657395039200723052) (lf 8117450179329202356244) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3391835)) (node (node (lf 127005338427527) (lf 864793388674187322) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906414733) (lf 1099005860212703327) (lf 15906414733) (lf 15906414733)) (node (lf 136905775554793) (lf 129749620326436) (lf 136905775554793) (lf 136905775554793)) (lf 138551552344088))) (node (node (node (lf 11208351879) (lf 1134992876326060048) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 1004384090159480844) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980353181) (lf 972888579313844232) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 972878686527619122) (lf 2105473) (lf 2105473))) (node (node (lf 46731190542357) (lf 688152) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 1004396186532397094) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584161895) (lf 9002956940865608237068) (lf 7584161895) (lf 7584161895)) (node (lf 3277107) (lf 8117477227315245695044) (lf 3277107) (lf 3277107))) (node (node (lf 8117288054694580748428) (lf 119858310889516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503777927) (lf 1062957271447494724) (lf 15503777927) (lf 15503777927)) (node (lf 16577880243) (lf 8707854076080038838292) (lf 16577880243) (lf 16577880243)) (lf 3244397)) (node (node (lf 1333096278577676296) (lf 12885590080) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 133605361377491) (lf 6789068426640514777096) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302812360920) (lf 120960775323684) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 878304193596047406)))) (node (node (node (node (lf 155659) (lf 107214598438966) (lf 155659) (lf 155659)) (node (lf 8633913990596238000266) (lf 917588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804250415315) (lf 1062924286098178056) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 8117396146029278461990) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 12885426192) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 81370236092436) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1044936275599523896) (lf 3293453) (lf 3293453))) (node (node (lf 14429642899) (lf 12080873500) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696652828) (lf 1004411580500721714) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15772246187) (lf 7231871355800711905300) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 990910679370924114) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 1135009372759359546) (lf 1564827) (lf 1564827)) (node (lf 1044953874094915720) (lf 1004423676739420234) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1135043461982863588) (lf 118758664650788) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3391869))) (node (node (node (lf 1089541) (lf 138551552344142) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 1004379691844468744) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133398212635) (lf 801715504489578504) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664527069) (lf 990910676418134054) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301723147) (lf 10469212184) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 1004423673115541524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 972868788372684812) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 1044953873154637880) (lf 3391773) (lf 3391773))) (node (node (lf 10537361555) (lf 1134992876326469660) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 122610043519032) (lf 17248559289) (lf 17248559289)) (node (lf 7584211023) (lf 8560117993903508357140) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 303139) (lf 102266795671606) (lf 303139) (lf 303139)) (node (lf 13624713357) (lf 127558315868264) (lf 13624713357) (lf 13624713357)) (node (lf 16577880279) (lf 945857082320945188) (lf 16577880279) (lf 16577880279)) (lf 1597456))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (node (lf 12953444525) (lf 1004418174752014344) (lf 12953444525) (lf 12953444525)) (node (lf 1810525) (lf 990866690986704904) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 1044928579018129450) (lf 2105567) (lf 2105567))) (node (node (lf 5570453523) (lf 100061195714584) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 111057050353700) (lf 136902151184567) (lf 136902151184567)) (node (lf 108203214782563847118569510) (lf 9002839847275296391180) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457321) (lf 1098993765584617532) (lf 3457321) (lf 3457321))) (node (node (lf 85837127663781805736280084) (lf 98967589912620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 134148203995196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255348851) (lf 7748542319452104507412) (lf 8255348851) (lf 8255348851)) (lf 3178845)) (node (node (lf 1035927981061849222) (lf 12482887738) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 630578717038575624) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775456441) (lf 945863679390810148) (lf 136905775456441) (lf 136905775456441)) (lf 107212853329948))) (node (node (node (lf 13356032135) (lf 1116987273641295888) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 76972189777932) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 990910674404868104) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 1062947375842558002) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046450943836164) (lf 14630469656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855786745484361882) (lf 882796792805621798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16712016101) (lf 8707854071681992327180) (lf 16712016101) (lf 16712016101)) (node (lf 3473719) (lf 8707809066472044118084) (lf 3473719) (lf 3473719))) (node (node (lf 990879889489035404) (lf 819754099905314862) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1777863) (lf 1004413780866187334) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 765703198936973348) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375473)) (node (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 7748299118475156291592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854497302006923448) (lf 1044956066809085988) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 107214598996022)))) (node (node (node (node (lf 1204357) (lf 12483584058) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 138552827412566) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164759) (lf 747672308961034248) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 882796790993616934) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 24740957921293) (lf 7516831760) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508503) (lf 1004400583371014164) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892515) (lf 828739301008506892) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 8117450199120411656248) (lf 3440913) (lf 3440913))) (node (node (lf 963870385950048390) (lf 100066027552796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 990889780932476978) (lf 516143) (lf 516143)) (node (lf 110016824881924623630630956) (lf 8117315071340380995604) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293509) (lf 9003002015344788996178) (lf 3293509) (lf 3293509))) (node (node (lf 1826959) (lf 1135012671294242880) (lf 1826959) (lf 1826959)) (node (lf 12175256455500754599946) (lf 1062972121162809418) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135041812513980596) (lf 1098971775351734308) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 1597524) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 1004393985495842824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003542139091) (lf 7231952413996934955016) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606910172) (lf 8707908129171172032550) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11745222795) (lf 819749693805658136) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 1098983322371915796) (lf 4362543159) (lf 4362543159)) (node (lf 7852564517) (lf 765688906493804556) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8707908139066776682552) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 85769423847452) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 107758515421244) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 118757188403220) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 1368227) (lf 9298023804341949300790) (lf 1368227) (lf 1368227)) (node (lf 1810629) (lf 1044956066809110620) (lf 1810629) (lf 1810629)) (node (lf 16577650871) (lf 1062950674377408548) (lf 16577650871) (lf 16577650871)) (lf 12080930840))) (node (node (node (lf 4764803079) (lf 12079792144) (lf 4764803079) (lf 4764803079)) (node (lf 1573038) (lf 1004423672310235144) (lf 1573038) (lf 1573038)) (node (lf 68725718556701) (lf 7453367386077380771848) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 8707746001783609655338) (lf 2056415) (lf 2056415))) (node (node (lf 14161191059) (lf 864793387331960856) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 14967046180) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638257831) (lf 1044912086343712780) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 134154915053628) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 9150404810258172526636) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 1004413780731969604) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986896947) (lf 8560235087493820203028) (lf 7986896947) (lf 7986896947)) (lf 3514795)) (node (node (lf 7046750245) (lf 117660227125306) (lf 7046750245) (lf 7046750245)) (node (lf 50033618231379) (lf 630578718649188360) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956283577) (lf 1062957271447273508) (lf 141303956283577) (lf 141303956283577)) (lf 1116999920441557020))) (node (node (node (lf 9195012228) (lf 105565196386320) (lf 9195012228) (lf 9195012228)) (node (lf 8929043885775664726162) (lf 1004411577950584844) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 843877) (lf 8560280116893024223240) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 9002893911361545863218) (lf 17249050817) (lf 17249050817))) (node (node (lf 810733704834072708) (lf 16912449560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026797) (lf 1004418176765280294) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 747678904554389524) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 1062968272469459012) (lf 3506491) (lf 3506491))) (node (node (lf 778273) (lf 105564793733166) (lf 778273) (lf 778273)) (node (lf 14564253833) (lf 990900776048754758) (lf 14564253833) (lf 14564253833)) (node (lf 13724936103172250681444) (lf 882796790993436708) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506545)) (node (node (lf 90068884478223274941366282) (lf 1135012667536048192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 9002677715489687502856) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 1099005860212703268) (lf 8389615675) (lf 8389615675)) (lf 117660831875158)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 16643981424) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061472918) (lf 8560036922513145774088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 7748515307749944885286) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11610988683) (lf 14630469648) (lf 11610988683) (lf 11610988683)) (node (lf 101717107957927) (lf 1004410478975811604) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 945832893064970252) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 7748542339243313807416) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450345598996) (lf 102265050841116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 1099000916571226162) (lf 1564847) (lf 1564847)) (node (lf 139104127639725) (lf 7231889370199221420052) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227975) (lf 1098999269853921372) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 12080513108) (lf 2214830097) (lf 2214830097)) (node (lf 14698504331) (lf 122610043732050) (lf 14698504331) (lf 14698504331)) (node (lf 8121147447) (lf 118759201587236) (lf 8121147447) (lf 8121147447)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 14631329882) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 74773166522376) (lf 11745452199) (lf 11745452199)) (node (lf 138003542139035) (lf 8560117987306438590472) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056863) (lf 828755793951522858) (lf 1056863) (lf 1056863))) (node (node (lf 1224988445433233416) (lf 11677319192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639543) (lf 122607492284452) (lf 8120639543) (lf 8120639543)) (node (lf 15638241477) (lf 8117333081340843999244) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 118760409694268) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 122609640030268) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 7305793440084505690132) (lf 62129856946281) (lf 62129856946281)) (lf 3408215)) (node (node (lf 1368103) (lf 1116992771199762486) (lf 1368103) (lf 1368103)) (node (lf 1810573) (lf 1098999263142862940) (lf 1810573) (lf 1810573)) (node (lf 70926621122665) (lf 115454224334884) (lf 70926621122665) (lf 70926621122665)) (lf 13086916632))) (node (node (node (lf 9597689991) (lf 837755296490422288) (lf 9597689991) (lf 9597689991)) (node (lf 63225878470707) (lf 1062972116733624328) (lf 63225878470707) (lf 63225878470707)) (node (lf 12839492372788973043740) (lf 8560172030501967134728) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023615) (lf 1044953872215113770) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 12885426200) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 129749620613156) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 8117450174931155845132) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 1099005860212703292) (lf 3506479) (lf 3506479))) (node (node (lf 121506840682645) (lf 981879282807242796) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736546106338197510) (lf 990899676537126980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846332147) (lf 1044953870738718740) (lf 16846332147) (lf 16846332147)) (lf 3342691)) (node (node (lf 3825508361) (lf 138550948364346) (lf 3825508361) (lf 3825508361)) (node (lf 102158438020456222141603906) (lf 8559919828922833928200) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956185305) (lf 1044946171204288548) (lf 141303956185305) (lf 141303956185305)) (lf 11544059948))) (node (node (node (lf 2885804043) (lf 100061195714576) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025331) (lf 118756651819020) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 666609713080860684) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1098997068280528946) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 8043555121041219354652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860077) (lf 1062972118746890278) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 882786895388770324) (lf 16040960235) (lf 16040960235)) (node (lf 3309885) (lf 8707908145663846449220) (lf 3309885) (lf 3309885))) (node (node (lf 778255) (lf 136351119769646) (lf 778255) (lf 778255)) (node (lf 1613961) (lf 1062958370959122502) (lf 1613961) (lf 1613961)) (node (lf 13724936103172250566740) (lf 1044926379994693668) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3252619)) (node (node (lf 129204361732267) (lf 14362001486) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 828737101985251336) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 8560054953404329705510) (lf 16980599003) (lf 16980599003)) (lf 138550545711171))))) (node (node (node (node (node (lf 155653) (lf 963877534855512118) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 14362001492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 118756382900232) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 828753594928267302) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624254603) (lf 12482723856) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319124) (lf 1044957718492545036) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925349) (lf 7748299120674179547148) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 945857082320977976) (lf 3326211) (lf 3326211))) (node (node (lf 5838659603) (lf 837768497206870044) (lf 5838659603) (lf 5838659603)) (node (lf 68723570745373) (lf 1062972119015325738) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943787) (lf 1062930883167944724) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 8117513259410799607882) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 864793395116638266) (lf 1826977) (lf 1826977)) (node (lf 1777801) (lf 118760812568650) (lf 1777801) (lf 1777801)) (node (lf 139104933028021) (lf 882798990016725028) (lf 139104933028021) (lf 139104933028021)) (lf 3539321))) (node (node (node (lf 1335443) (lf 1597518) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856010252) (lf 14967046207) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51133398278219) (lf 972870987127537672) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 9002893904764476096550) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 774704907278172292) (lf 837755296490422296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968418983) (lf 1004418175557320724) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 1098955282677268492) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 972892980581646392) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 864776897878818844) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1004418177973239864) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980484269) (lf 7231952420594004721684) (lf 16980484269) (lf 16980484269)) (node (lf 3260747) (lf 9003074085033454960744) (lf 3260747) (lf 3260747))) (node (node (lf 12953329821) (lf 16644472952) (lf 12953329821) (lf 12953329821)) (node (lf 1663117) (lf 120960775348316) (lf 1663117) (lf 1663117)) (node (lf 16712130791) (lf 101159096746020) (lf 16712130791) (lf 16712130791)) (lf 107214597963792))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (node (lf 16040452239) (lf 1004411577682149384) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029675162) (lf 909801896486076424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 882798990016872490) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 136351522422808) (lf 3422724115) (lf 3422724115)) (node (lf 8120639513) (lf 122608700391460) (lf 8120639513) (lf 8120639513)) (node (lf 7047274567) (lf 972878683977482252) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1044946171204288572) (lf 3309861) (lf 3309861))) (node (node (lf 51129237020685) (lf 9298275991627431346204) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 127558314950716) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1657395039200723048) (lf 8560172037099036901396) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440987)) (node (node (lf 819750800901554310) (lf 105565599039546) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906611341) (lf 1099005867393450088) (lf 15906611341) (lf 15906611341)) (node (lf 136905775554777) (lf 134148203708452) (lf 136905775554777) (lf 136905775554777)) (lf 98966986522652))) (node (node (node (lf 13355835527) (lf 98967589584912) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 76972189581324) (lf 133602945179827) (lf 133602945179827)) (node (lf 138553297944732) (lf 972892977360420872) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 9002839868166017318962) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182728842672787832836) (lf 136347495596056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001260109995) (lf 801731999512805414) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121032807) (lf 990910674673303564) (lf 8121032807) (lf 8121032807)) (node (lf 3309875) (lf 972892981386952772) (lf 3309875) (lf 3309875))) (node (node (lf 990879889489084564) (lf 11543642156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575395639430) (lf 1098986069003329604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846315731) (lf 9003001981259928535060) (lf 16846315731) (lf 16846315731)) (lf 3309933)) (node (node (lf 1333122668064718884) (lf 1116998268757901376) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 133605092909203) (lf 666607515668217864) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445854497302812360888) (lf 127557845188644) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 107214061338670)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999922186387510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 16643981396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748119) (lf 1098953083654012936) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 8560118003799113007142) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624500363) (lf 1116998268757737488) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 122605478903828) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 9002677717688710758412) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1062950674377441336) (lf 3326221) (lf 3326221))) (node (node (lf 12282159239) (lf 98966516400156) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 1004413779524010034) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 7453232284685629177876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 1062968273408983122) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 105565196550208) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 1044946171204460618) (lf 58829979639883) (lf 58829979639883)) (node (lf 9298276040563618513076) (lf 990885382684229668) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3416479))) (node (node (node (lf 872488965) (lf 117660831105108) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 1004384089891045384) (lf 15906218125) (lf 15906218125)) (node (lf 50033349713947) (lf 7231925392399170682888) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 1044953871946678310) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154239495) (lf 1116978477548142616) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 1044916484390510612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 8560036924712169029644) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 1062968271664152632) (lf 3440925) (lf 3440925))) (node (node (lf 10537361547) (lf 963856087936303132) (lf 10537361547) (lf 10537361547)) (node (lf 17248559265) (lf 1004423675531460664) (lf 17248559265) (lf 17248559265)) (node (lf 7584210991) (lf 8707691946493453205524) (lf 7584210991) (lf 7584210991)) (lf 3490127)) (node (node (lf 319523) (lf 864791189650931766) (lf 319523) (lf 319523)) (node (lf 15906611403) (lf 129756868477023) (lf 15906611403) (lf 15906611403)) (node (lf 16577880247) (lf 118759604289572) (lf 16577880247) (lf 16577880247)) (lf 107212852920344))) (node (node (node (lf 882786900221427845) (lf 136352529055856) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12886327468) (lf 118756383383560) (lf 12886327468) (lf 12886327468)) (node (lf 68725718605909) (lf 1044909887320457224) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 1062942977796046890) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 12214255640) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 122609103093796) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040927463) (lf 882782497342455820) (lf 16040927463) (lf 16040927463)) (node (lf 3522857) (lf 120960775323708) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663781805736280076) (lf 12081004588) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1876165) (lf 891820484734795844) (lf 1876165) (lf 1876165)) (node (lf 7852679251) (lf 972888580119150612) (lf 7852679251) (lf 7852679251)) (lf 3244381)) (node (node (lf 8486322024707295297670) (lf 1135009369000886330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 6124949611188743929864) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905775325369) (lf 118760409694244) (lf 136905775325369) (lf 136905775325369)) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 1135001672419213328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945163411) (lf 882782499154460684) (lf 133602945163411) (lf 133602945163411)) (node (lf 778319) (lf 1044953869933412360) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 1098976173398392882) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981046451145187332) (lf 1135026961187029016) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1126004372998078634) (lf 1004410480183771174) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136355080093924) (lf 9003001976861882023948) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506487) (lf 9002956971651933814852) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 12081020974) (lf 270363) (lf 270363)) (node (lf 1908935) (lf 1004418178912763974) (lf 1908935) (lf 1908935)) (node (lf 2007157) (lf 801731996492808228) (lf 2007157) (lf 2007157)) (lf 3441009)) (node (node (lf 32438747488267) (lf 12885819456) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970752647314) (lf 972858892499451912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445854496202495295672) (lf 1062970465587003428) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 102266662314042)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 14630649946) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061571270) (lf 7231871349203642138632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 118758396362790) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9887652997285959254020) (lf 688144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93694038668630720082395158) (lf 1004403881905946644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990891) (lf 76969840771084) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560172056890246201400) (lf 3457297) (lf 3457297))) (node (node (lf 31337759285257) (lf 9297978754052024352796) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 1044957721042681906) (lf 1581247) (lf 1581247)) (node (lf 13429734148749317144620) (lf 8560036929110215540756) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342661) (lf 9003056058540317540434) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627507527822) (lf 12080283726) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 1098989367538212938) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135043461982748852) (lf 828760191729549348) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 138551552344148) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 1004396184519131144) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439131) (lf 7453313342881852227592) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 9003056034351061729318) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222791) (lf 11543085080) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 1099000914557960212) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 7231889365801174908940) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 9003074058645175894072) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 1116978477548601372) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 122608700391484) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 1044916484390223892) (lf 16040943791) (lf 16040943791)) (lf 3277139)) (node (node (lf 1400995) (lf 12214452278) (lf 1400995) (lf 1400995)) (node (lf 1941701) (lf 1044957723861254236) (lf 1941701) (lf 1941701)) (node (lf 9150697582724241866934) (lf 1098979471933243428) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13087703064))) (node (node (node (lf 2617368583) (lf 5637341200) (lf 2617368583) (lf 2617368583)) (node (lf 1573036) (lf 1044909887320743944) (lf 1573036) (lf 1573036)) (node (lf 1567320846287716436) (lf 7748515291257270468616) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2056383) (lf 9002893906963499352106) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 12482723864) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 120952655151140) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911047) (lf 1062926485121630220) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 1044956066809086012) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230805) (lf 102266124582956) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834057990151) (lf 1004418178778546244) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255332403) (lf 8707809040083765051412) (lf 8255332403) (lf 8255332403)) (lf 3162467)) (node (node (lf 3825524745) (lf 119859250413626) (lf 3825524745) (lf 3825524745)) (node (lf 47834460741651) (lf 7231754255613330292744) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905641238745) (lf 1098986069003108388) (lf 136905641238745) (lf 136905641238745)) (lf 1135014318951071772))) (node (node (node (lf 1138699) (lf 12080283664) (lf 1138699) (lf 1138699)) (node (lf 8929061900174174208146) (lf 909804096918732812) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 876645) (lf 9003001974662858768392) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 9002920932959310135346) (lf 17249018049) (lf 17249018049))) (node (node (lf 85771907383428) (lf 1135043453861691416) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 122610043371558) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449960523) (lf 765693303332306964) (lf 7449960523) (lf 7449960523)) (node (lf 3522875) (lf 1098997069488488516) (lf 3522875) (lf 3522875))) (node (node (lf 221207) (lf 11677581358) (lf 221207) (lf 221207)) (node (lf 15637995657) (lf 1004423676470984774) (lf 15637995657) (lf 15637995657)) (node (lf 13724936103172250681428) (lf 909818389160312868) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539313)) (node (node (lf 90068884532266470469812234) (lf 9298276011418640646208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 747672307484622856) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 1099008059235991588) (lf 8255135803) (lf 8255135803)) (lf 1474723)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 16912449648) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798001593970114710) (lf 8707610875103090622472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 972885282792177702) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 95118293049477) (lf 917520) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957911) (lf 891794096455729172) (lf 101717107957911) (lf 101717107957911)) (node (lf 1597603) (lf 118756651335692) (lf 1597603) (lf 1597603)) (node (lf 3277077) (lf 972888582535069752) (lf 3277077) (lf 3277077))) (node (node (lf 10330428896601853558792) (lf 837755300114546716) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 101161445589048) (lf 1581121) (lf 1581121)) (node (lf 15906726061) (lf 8707628896098669903892) (lf 15906726061) (lf 15906726061)) (node (lf 3342663) (lf 1062977069904658536) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 138550545711188) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 1004423677276291154) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896951) (lf 990889780730806308) (lf 7986896951) (lf 7986896951)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 119859854573658) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 122604673794056) (lf 11745452175) (lf 11745452175)) (node (lf 138003407855819) (lf 8707691939896383438856) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056831) (lf 972878685990748202) (lf 1056831) (lf 1056831))) (node (node (lf 1224996691971784716) (lf 100067638165528) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 122607894986788) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443613413) (lf 8707628891700623392780) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 990899676335603772) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 10469900316) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 14967046204) (lf 1663171) (lf 1663171)) (node (lf 70926084186217) (lf 7453367392674450538516) (lf 70926084186217) (lf 70926084186217)) (lf 3490135)) (node (node (lf 3691372583) (lf 12214730806) (lf 3691372583) (lf 3691372583)) (node (lf 1941645) (lf 1099000919389798492) (lf 1941645) (lf 1941645)) (node (lf 66528306077753) (lf 14496006180) (lf 66528306077753) (lf 66528306077753)) (lf 1335320))) (node (node (node (lf 10134560903) (lf 864776894657298448) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 1098953083654496264) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 8707745983091911983112) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 1062968270724628522) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 1116998268757737496) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 129757338239012) (lf 33539064422427) (lf 33539064422427)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 1099008059235991612) (lf 3522863) (lf 3522863))) (node (node (lf 121506840682637) (lf 11543412780) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 1004423676336767044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443662547) (lf 1062968269248233492) (lf 16443662547) (lf 16443662547)) (lf 3539303)) (node (node (lf 7046897701) (lf 1135009369001164858) (lf 7046897701) (lf 7046897701)) (node (lf 102157552558725185994768402) (lf 8707493781512778776584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956185273) (lf 118761349333028) (lf 141303956185273) (lf 141303956185273)) (lf 13087637548))) (node (node (node (lf 5033517067) (lf 963870381587218448) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 122610043158540) (lf 134702322573461) (lf 134702322573461)) (node (lf 876579) (lf 6124985642184786214924) (lf 876579) (lf 876579)) (node (lf 3219847) (lf 9003056040948131495986) (lf 3219847) (lf 3219847))) (node (node (lf 98966516703364) (lf 94568469331996) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570860061) (lf 1099000915765919782) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 945837291111481364) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 9003056050843736145988) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 138550143057966) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638143173) (lf 1062972120894373958) (lf 15638143173) (lf 15638143173)) (node (lf 139104933028083) (lf 1062940778772611108) (lf 139104933028083) (lf 139104933028083)) (lf 3424633)) (node (node (lf 102815948431499) (lf 14630469710) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 74770817515528) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 8707628905994274553894) (lf 16980598971) (lf 16980598971)) (lf 138551552802940))))) (node (node (node (node (node (lf 286725) (lf 12215148598) (lf 286725) (lf 286725)) (node (lf 8633913991695816810658) (lf 14630469716) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12618104422856248672326) (lf 990866690986508296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 7231952430489609371686) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476787339) (lf 1135009369000722448) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751380) (lf 1062926485121916940) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990885) (lf 972858892767887372) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 118759604322360) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 864790094971142172) (lf 5838921751) (lf 5838921751)) (node (lf 11658630518499585654812) (lf 882803389875388466) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16846250187) (lf 1098959680723779604) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 9003002010946742485066) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 102266661666874) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 122610043666506) (lf 1908873) (lf 1908873)) (node (lf 136905641205941) (lf 909820588183601188) (lf 136905641205941) (lf 136905641205941)) (lf 3187075))) (node (node (node (lf 1597587) (lf 13087146062) (lf 1597587) (lf 1597587)) (node (lf 11611234445) (lf 127558314950719) (lf 11611234445) (lf 11611234445)) (node (lf 67626206978131) (lf 8560054936911655288840) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719085) (lf 7748542329347709157414) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154255887) (lf 864776894657298456) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 118757188689940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 747674507984289804) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 8117513249515194957880) (lf 3473689) (lf 3473689))) (node (node (lf 6107144219) (lf 9150449837458353291292) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 118760075100216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135037413930598572) (lf 972878684514353172) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293515)) (node (node (lf 12886220956) (lf 16912908412) (lf 12886220956) (lf 12886220956)) (node (lf 14832722117) (lf 122610312216668) (lf 14832722117) (lf 14832722117)) (node (lf 16712130775) (lf 882806686598234148) (lf 16712130775) (lf 16712130775)) (lf 13086916624))) (node (node (node (lf 10000375941) (lf 16644595832) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 909801897895477256) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029609626) (lf 945830694041911304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 118758664798250) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 837769590141796376) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719541) (lf 108858027065380) (lf 106115288719541) (lf 106115288719541)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 118761349333052) (lf 3326245) (lf 3326245))) (node (node (lf 51131384569877) (lf 819754099771097132) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 129749620613180) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200706664) (lf 8707745989688981749780) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490139)) (node (node (lf 1035927981531652258) (lf 864793390553235514) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062970471896088716) (lf 1099008059235991647) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905775554745) (lf 891820483057057828) (lf 136905775554745) (lf 136905775554745)) (lf 107214464581660))) (node (node (node (lf 11208417415) (lf 94563637493776) (lf 11208417415) (lf 11208417415)) (node (lf 102816485367955) (lf 122604942032908) (lf 102816485367955) (lf 102816485367955)) (node (lf 1826911) (lf 8117513223126915891208) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 882803388063383602) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182981046451145187346) (lf 138546787287064) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 138001260109979) (lf 1004400584578973734) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121098345) (lf 1044953870201847820) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 8117513256112264724548) (lf 3359031) (lf 3359031))) (node (node (lf 990879889489084556) (lf 136350985551916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630405) (lf 1099000917779185732) (lf 1630405) (lf 1630405)) (node (lf 16846315699) (lf 9003056024455457079316) (lf 16846315699) (lf 16846315699)) (lf 3342701)) (node (node (lf 1333122668064718856) (lf 1135012667535818816) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1089990970954113218) (lf 7231790284410349322248) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812229816) (lf 129756868476964) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 11678277678)))) (node (node (node (node (lf 1106053) (lf 1135014320695902262) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 16912449620) (lf 1417261) (lf 1417261)) (node (lf 135804250415255) (lf 6272640657369000624136) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019261) (lf 8707691956389057855526) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7453250302387237781643) (lf 1135012667535654928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 1004393986301149204) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990887) (lf 747674506507878412) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 7748515317645549535288) (lf 3375377) (lf 3375377))) (node (node (lf 14429642887) (lf 1135006072613863452) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 1004418177570586674) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 7748380189865518874644) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 1098997070428012626) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 12886376512) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 1044957722653294666) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135043461982863540) (lf 1044928579017981988) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 119859854393428) (lf 1409359877) (lf 1409359877)) (node (lf 129753983303820) (lf 74773166325768) (lf 129753983303820) (lf 129753983303820)) (node (lf 104576584825608357357961242) (lf 9002812823478508863496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975724) (lf 1098997067475222566) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5301723143) (lf 1134992876326060056) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 1044957719029415956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 8707610877302113878028) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 1098997068683182136) (lf 3473693) (lf 3473693))) (node (node (lf 12550643867) (lf 981870486714220572) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 1044957721445335096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960527) (lf 9002839851673342902292) (lf 7449960527) (lf 7449960527)) (lf 3162451)) (node (node (lf 352291) (lf 105565330604086) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 129757339123820) (lf 14832722061) (lf 14832722061)) (node (lf 16577781975) (lf 990893079265738788) (lf 16577781975) (lf 16577781975)) (lf 94568939094040))) (node (node (node (lf 1105927) (lf 138551552344176) (lf 1105927) (lf 1105927)) (node (lf 12886327468) (lf 122610043125768) (lf 12886327468) (lf 12886327468)) (node (lf 51133398294557) (lf 1062924286098374664) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 972885283060613162) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1116992771199516696) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 122609640030244) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577798375) (lf 118756651532300) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 127557845188668) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663780156267462668) (lf 1135006073687605292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613957) (lf 1004411581708681284) (lf 1613957) (lf 1613957)) (node (lf 7852679219) (lf 972892978165727252) (lf 7852679219) (lf 7852679219)) (lf 3277149)) (node (node (lf 3825524773) (lf 12482936890) (lf 3825524773) (lf 3825524773)) (node (lf 12322920488879339913230) (lf 6272523563778688778248) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956283625) (lf 990899676335603748) (lf 141303956283625) (lf 141303956283625)) (lf 13087506460))) (node (node (node (lf 1122313) (lf 11677319184) (lf 1122313) (lf 1122313)) (node (lf 6863008549520194945170) (lf 1004410478438940684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827035) (lf 1062968268442927112) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 972885283597484082) (lf 8657969217) (lf 8657969217))) (node (node (lf 99516339626131) (lf 917528) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 1004411579695415334) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925227) (lf 8707908114877520871436) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 990910678431400004) (lf 3522871) (lf 3522871))) (node (node (lf 270359) (lf 9150404811357684154414) (lf 270359) (lf 270359)) (node (lf 1630345) (lf 118760544133190) (lf 1630345) (lf 1630345)) (node (lf 68727597867093) (lf 828753594659684388) (lf 68727597867093) (lf 68727597867093)) (lf 3457393)) (node (node (lf 58827831894059) (lf 136352327729216) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 8117233999950018412552) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 1098999263142838308) (lf 2056315) (lf 2056315)) (lf 13087703118)))) (node (node (node (node (lf 1597573) (lf 107214866874426) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 136354072559706) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191327264458147414166) (lf 972868788104249352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 1044926379994873894) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 95118293049483) (lf 136347495596048) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407855638) (lf 122605479100436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 882782497342259212) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 9002893914660080746552) (lf 3490065) (lf 3490065))) (node (node (lf 84626873552489231146975240) (lf 837755297832845340) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 1062972119552196658) (lf 1564859) (lf 1564859)) (node (lf 13429788191944845590572) (lf 9002758786880050085908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162439) (lf 1044956074325377116) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 1474638) (lf 1318945) (lf 1318945)) (node (lf 12175328519691862294538) (lf 1099000918181838922) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2023543) (lf 97860561813540) (lf 2023543) (lf 2023543)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 1004403881100640264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139083) (lf 972878683709046792) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204256988) (lf 801734196187250730) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 95667109314694) (lf 1116987273641295896) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023607) (lf 122606686879780) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 7748398199865981878284) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 909834881834975292) (lf 3440927) (lf 3440927))) (node (node (lf 12550627467) (lf 1134992876326518812) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 122608834625596) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 1062930883168141332) (lf 16040911023) (lf 16040911023)) (lf 3293523)) (node (node (lf 1466531) (lf 963870381587464246) (lf 1466531) (lf 1466531)) (node (lf 1613965) (lf 1062970465587028060) (lf 1613965) (lf 1613965)) (node (lf 2039929) (lf 107756703416356) (lf 2039929) (lf 2039929)) (lf 107214597963800))) (node (node (node (lf 4764917767) (lf 196624) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 1044957718224109576) (lf 1466419) (lf 1466419)) (node (lf 1567303803656110108) (lf 972885280778911752) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023663) (lf 8707809052178392956970) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 1116994970222805016) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 122610311200804) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040911015) (lf 1098955282677465100) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 1062970465587003452) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 118760409915460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7718199347) (lf 9002956945263654748180) (lf 7718199347) (lf 7718199347)) (lf 3260771)) (node (node (lf 7046897703) (lf 12483166266) (lf 7046897703) (lf 7046897703)) (node (lf 63228026216531) (lf 972854494452875272) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641238713) (lf 118760812396580) (lf 136905641238713) (lf 136905641238713)) (lf 98967590559788))) (node (node (node (lf 2885787659) (lf 1474576) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 945832893937762316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (node (lf 141304157634752) (lf 8707809056576439468082) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 98966516703378) (lf 6862963500321660567580) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311931) (lf 1004423674323501094) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 828743699055018004) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 8560280149878373056580) (lf 3178813) (lf 3178813))) (node (node (lf 778267) (lf 11677630510) (lf 778267) (lf 778267)) (node (lf 1777861) (lf 1044943972181205062) (lf 1777861) (lf 1777861)) (node (lf 13724918087124272316500) (lf 118758396182564) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3277173)) (node (node (lf 102816082665643) (lf 117653516222542) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 765686706262540296) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 765703200144965670) (lf 16980599027) (lf 16980599027)) (lf 1597620)))) (node (node (node (node (lf 1597575) (lf 13086916686) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 138555109113976) (lf 59927477723173) (lf 59927477723173)) (node (lf 16711885015) (lf 9002758780282980319240) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 8117450189224807006246) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537246853) (lf 16643981328) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669491) (lf 1004411578487455764) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 990868890009763852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 8117477220718175928376) (lf 3293461) (lf 3293461))) (node (node (lf 10330428900450345598984) (lf 9150422815860589019164) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806208975238779568160) (lf 882806688410271800) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980484325) (lf 9002776801278559600660) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 1099005866923688040) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 14362771542) (lf 2214797329) (lf 2214797329)) (node (lf 1663173) (lf 1044957723190165586) (lf 1663173) (lf 1663173)) (node (lf 7986798647) (lf 1044932977064558628) (lf 7986798647) (lf 7986798647)) (lf 1335363))) (node (node (node (lf 4630814725) (lf 1135026965952036954) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 882780300131205128) (lf 16040452267) (lf 16040452267)) (node (lf 138003407855771) (lf 9002839845076273135624) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 8560118005998136262698) (lf 1007711) (lf 1007711))) (node (node (lf 1224996691971784712) (lf 105565196386328) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362543129) (lf 6375833636) (lf 4362543129) (lf 4362543129)) (node (lf 15906676933) (lf 9002776796880513089548) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 1044942872669356092) (lf 3178789) (lf 3178789))) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 1728707) (lf 120952655151164) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242088) (lf 7748515297854340235284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539287)) (node (node (lf 100617059360903) (lf 136351656640566) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 1062977062656868447) (lf 15906611397) (lf 15906611397)) (node (lf 13872528070710259515448) (lf 120952453562404) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1597464))) (node (node (node (lf 11208302727) (lf 85767544340496) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357025861650) (lf 1099000913752653832) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832853149) (lf 9002893888271801679880) (lf 14832853149) (lf 14832853149)) (node (lf 1827007) (lf 8707854088174666743850) (lf 1827007) (lf 1827007))) (node (node (lf 1220629) (lf 1135012667535654936) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 134148203995172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 8707745985290935238668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 972886384317087812) (lf 3162419) (lf 3162419))) (node (node (lf 121506572181645) (lf 1116987273641623596) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 1044942872669577284) (lf 15503909063) (lf 15503909063)) (node (lf 16443662515) (lf 1098997066267262996) (lf 16443662515) (lf 16443662515)) (lf 3506539)) (node (node (lf 7046733833) (lf 9298276008120105762874) (lf 7046733833) (lf 7046733833)) (node (lf 102158438020455122562727954) (lf 666607514057605128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956054201) (lf 990907372917112868) (lf 141303956054201) (lf 141303956054201)) (lf 1116987273641484332))) (node (node (node (lf 9597722763) (lf 12214255632) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 990868890211549196) (lf 134702591025301) (lf 134702591025301)) (node (lf 942147) (lf 6789068428839538032652) (lf 942147) (lf 942147)) (node (lf 3252619) (lf 9003074055346641010738) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 9150359765465805717532) (lf 1237015) (lf 1237015)) (node (lf 35738221912093) (lf 1004410480452206634) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906726091) (lf 118757188206612) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 9003074065242245660740) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 864791196093382710) (lf 1319067) (lf 1319067)) (node (lf 14564237449) (lf 1098987168514957382) (lf 14564237449) (lf 14564237449)) (node (lf 136905641320629) (lf 1098969576328445988) (lf 136905641320629) (lf 136905641320629)) (lf 3449251)) (node (node (lf 129205167038635) (lf 917582) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 882780298319003656) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 801731997163995174) (lf 16846315739) (lf 16846315739)) (lf 878304194132918326))))))
set_option maxRecDepth 524288 in
private def p28184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25fc1618982856b0ad415e8990856f231445e82b7117d3f5632786450bd53f4e01c834a9fa30c5c2ad855f05d93f3e0d7807d03e90d2e256834a9f9b12b42798331035e01dc01c81f51ef20d2a389c7510e251a7e3a8869e9f970cc40a28f6f094231d638a86a18dfa1a82633cc6718ea0fdc62c4fc9891a123c3044fc7890a121c3044f3589ba3cd27e2c4b709a63e427e1c6550ca2193c0e082af031e09227e0c6550ca2070c1244fbf8ce618ca7dec66906451a0625580310d013d062558f409f7712bc27981af00ee3e9c0f98fb99e8e1afa7dbcf910ce219827dac33b08e20d927d9c5cb0bba19827d8c07d03e51b7e3c386de9f5f3ebc0ed81d51ae53ebe70381d11b4d3eb67d684b3095e3bfa7d6cdd3095637527d5c0dd07dd0a5e18882969f5300cc1a341c9836601ac12181c89f430a6c79a4f9f8f2e1b62355c78d0d553e462fc85f7093d3e260d981c89e6b06cc79a4f7d862a0cba7bbc4b90bae13b27bac5fb08c218ca7b9c52d0a893dc629681bd04713a6618881bd0a5a08e40bc82988ec7011c7a980288d9f11bc18b86070cc11a0e2b480dd04e505ae2ac849f0b4a16420b4c16902fe05aa2f6c4811f22145a250c403018a03aa02cc4c900b20d7223fc4a108fe3aac6d684b71d5a12ec748803f0bda3a1c340c1ab0cff087c0dc45ed9d0e1b1434187130d8219fc3b1847f1d5612ec74883311b5a00fc25c8eaf096e3ab42508615043e0d2c28b86cf09e23a7223fc47f0d0230da2f4c5ed0c8e17a2731cf950d811c7e39c87970d451b3e20183fd07ee349c7548ea501a63a62340c1df1b5919ee309851688ff1a0423f8e91097e36b47568f751eee1a0423f8f731d2111fe7c48eaf1cc61534752847f08f61a0403a8021094212242438f711d520ff41a1870d0cf61c7c3678cc5010a3df474e4f719ee20e8474e4f878e2e1c327c0c2111d0d3dc63408f891d5e398c2a68ea508fe11ec03a8021094212242438f710e1a19ec38f8f7d872e108c1f646cf86823e2427086cf09853a66244848707ee3df2731cf811d5a12fc74883311b5a06ac3408075004200647c48eaf094212242418b2b1ee21c3433d871f0eaa1b3c662808501063a7471e84f709020e5c26384231c12131474c836509161224243848303960fb47b346cf89423e247578681097e3a447b887130d061b146d68f9f00323e8474e8f870e1a19ec3678dad035601d400c848b0906084c27b81d303e6398c7044fa18356023471e821303713e066d6850f0d023e2427084c31ee63e027c8c7610f0e1d527c0c6811eea3dde74e8085198a00dc0e98e091eee1b3c33d86bf1f013dde3408e9d011a38f42798f75035601d400c848b090607cc731c23103911a067c98f891d5e3e4424584891b5a3e8474880450052398c7d48d27007612fc75681ab0942120c7bb81c91c7a08c4279821503721afc361867b0d021b3c3bb81f31f5a01f47d58ea89cc715342a78ea501ba398a7d6c613080215e27d5c3a71d393ea67c88f8a9f4f06ac01b822103713e8e27885149f4336b401f833103563e447c48eaf1f4201040218cc51a4e3dbc38986830d8a3da41098f869f4336b401f8f911f123abc250848b091200a47d087130d061b147c3803f1f463a1a7d2c13d01d53e8e0d5821103713e861988f6f0696349c1fb80d31d493e7e25f8dad007e3a427c9cf931c113e76052815302b206527c8cf911b593e6e1a38f998a2e3e5e3878f958ef61d8a7c9c1d31b593e4602f81d31c113e3e30a85789f1b04f407a4f89894213046d68e91066200fc7c486c50d061c4c1a34f899b5a1304748803f035612847c481b89ef33de43674f8b808601ca7c4cdad097a3e167c28eac9f0f3ddc71e4f85843e3a1a7bbc48b0906074c7bb4f838d021ddc2bc4f81835612840dc4f7f8b6604441554f7d9d4a10c41f64f7b8e3e3de63c3870c9eef382411d81c89eeb08541108e3d010633127b9c4bf1d5a13c419a8dad09823abc250848700ea008c01083b7198a08841d98ea90c263d6c3b0867b0e3e0e5c211842507da3a927b8c3311ede349c010801106860d1c1fe80391d5233140af80f49edf12c401e840306953db62b3860704e93dae1fd80c701d53da625981b89ecf16cc08884189ecb03ac361869d8ed21a727b1c5c30b9e19827b0c1030b32047c2e080fd8d521d4c3c140f781fa004c07b4f5f810602927aec5c90bb61982079cf5301e53d6e27885169eb318141764f57893e14e42ad86609eab020c11d82089ea7033c06681948c6f08646c646358c6a191431b4f31836e09f47984f518c8615143ca8f4f8f2e1daa7a6c7870e3d1c5e33d87169e97034407c4f4989e613c46c34f478f0e1b3a7a2c2191b6d001e003800309e607ca39ac6810e693d0e06980f49e83185428b4719804203d2371c6810dc519f633e87189e7f1c8c3bd87328e4f1c9c3694f3d8cce1512393c6830e4d1b8637086d18ef61b4234ac7710d293cee085810f00513ce6086810900513cde2fd813108893cd603581ca864b0c34192459584f20344139458f8b2a121c2c74f339d220fc47524f3181a2157c1394f2f8302061c0b3426b825e09ac1754f2d8c9a192c0aa815b03293cae0c1818902cd3ca63268645025e0bba07dc04701f53c9e7938f29005a00c463d4f299e4e2f7c01b8bc89e4f00bc01a803b1795) (q (ReplayFast.packedGroup 6 0x1a6405e50498c0e11223c9c6210d671acc3c950479972088472e4fdf829a3f7c05e504580be3e22821c4d31f114106081811ea07f04c4223503d8a560f3281dc0a90a5602fc0ef8544a07312bc1108fa71cc6145a31cc1390c0e111a2a3c0e3029515062a386390a8140de3378324a05f1a5c38347758ed21512384c7090ee9409e3548706a04714ac2a2472b8e561a3a80ac4d31fdd3fce05f86990a893f7e34a86ae8e6b1cd43884fcb8daa1af27e2c071012603027dec05b00ba06527ddc4b709d93ec60be875a9f5302f42a186998d321dd27cec041014a3e6e00c80729ed312c48154f55896e404a717c0a9017d340606e856904e926c60db8ff29193011c7ce48c586623e6a3cec1b31c5d1e6e2598f8e8cf712ac33d4799862e40ba3cbc46920291e5618d8d008f1b00cc462478b86263f7a3c3c8c913611dee0d98fc48eef0c347de434b86620d2a3b8c2211f751dbe1988fa88ea700f47e5475189ee3ec23a3c03b1ed1128601e84a08e1706d47aa4327861a0c9a11bc313046d07c60d781f083eb06bc0fa41f3835e07ca135c31904d50d5e199835686bb0ccc1ae429986220a6211cc313047108ce1898232872b0cd41ca429586220a5211ac313046906e60d581b884bf06c412f4323861a0c8a190c30d06410c7e186831e868f0cc41a3434386620d0a1acc33306b10d6e199835a87b70cdc1ed43e1866e0f821eec33707b90f3623683cc8d6f1c2c35b47098e161c2237ac70b0de91bbe38586ee8dbb1c2c36e46cd8e161b3234cc70b0d3105f63a9817c8d631d4c358472d8ea61cb237ec7530e8d1a5e3a986968d531d4c354400d8dfa0032363c6fd0d8d1a3637e868c8d171d4434547378ea21cda3b4c7710edd1b2e3b886ca8ebf1e343c547438f1a1d0a36bc78d0dad1d5e3cb87568d0b1e5c34247418f2e1d0239cc7970e711cae3cb872a8de31e5c37846e78f2e1b9a3aec7690eed1d3e3b4874e8df31da437c474d8ef61d32391c77b0e451a263bd86888eab1e1c3aa46798f0e19e2397c7870e5d190e3ce86428eb71e6c32147598f32190a3abc7950c8513e63af84f889971d7426544818eae12023aac75509011af63ad84808d771d64240417d8d7605f235cc6b902f91ade35e817c8d6b1adc0be46858d6a05f2006c685001919e633c800c8cff06ac255867e85bf0c3c16f42e1861e0b82217c469085d101e2358406881311ac20443cf88da0f3a1c9c33507250e5e19a839687230cd41c843df866e0f7a808c1b5204d400e18b9010865f0c541974fef83663fba7f2c3171fc93ff619f8ffc9f4313747d04fcf89ee3f3a7e0c0b51f813eae2b48faa9edf0cc47b74fa7895e3e9a7b6c1b71ed9016619980589eb30c5c7ac4f3788c23cda124c31b049108160da8204841306d41044207836a081a220c46f08810e7619e839c8b2b06dc2ca42a986320aa2156c31905590abe18c82ae87cf0cfc1f342ed862e0bb2175c31705d5072e0d981ca838f06cc0e341cd83660732105c1b5041509be0db826e84e706dc13943ef867e0fba1f4c33f07d107160d981c4883b11c420e441b88e2106a20cc47108310a9e18c82a685570c641554277836e09da138c1b704e109d60db8274841b06d4106436586760d921f6c33f07d910562388414882f11c420b444988de1122222c46f0889110e2378442888f11bc2234fed8676408a7bfc33f1fd9127624e90029ecf11c47b34683836e1a0a3bfc3191efd1a963bf86a49c5f3cd40e584d30715072626e81c89a2334447175035807a0d22819c0eb18ea0d22364c77f0d9140c60388bfa8e7b1d4c39e46e98efe1ba2817c1f705d540b60978160a05715dc1a490298e261de2714c0c51ffd343e6878e28a04f08f40438208a04b017c035838aa04701ac26e8364a04306dc2fe85f704ed02ce05a80b300510d261988348a03f124400f8f88a03b40741fd83f71a8140766a784031dc90fae19f83ea9a2338742018d109a1f407468784031c3540761fd83f71a15406e0ce82f5203304940a54ee787f63b9a80bc40307f63ba2359c70b0d65405609485f507a610ba808c5fd05d9340610182ec97df34046e58cfb07ea373a3bec77f0ef9232616282bb058223225eccc4d17b6050c5f84bc9a0222f640a3814917912f665f7814317b1404e26984eca0232f945e981451895403e02f8f8a9e27359477c83f91e253ffe198803d01d231d41a443eb8ad20faa4d8c9b11ffd4036096809702c1402e23885af06be106a714cd171c520fe47125009956a2e8c1fc8b669d9734e476583f91d850fae06e83eaa00f011c1138f5ea00b23c4038889ea007124400f81ca85df0c5c177500180be01ca36ac6fd0da926c615f82b913613ffe46782b311b93ff606983ec9ff7005c00f80729ff3010c07a8ff7803601ca7fac47108413fce13b802904023fc609b82f09fdf017c0e54fed88de11c41f34feb89b6135c330425d836209727f4c3f918ad3f9e19f80d307d53f962fe82ee9fc731ac1fa8c649a033f8c67e83f11a013f8e1ff83f91bbd0cbe339832e9fc30cfc1f54f4f8366134c0e346d99e9e1b627efc0a704710bc618b82f09fbb0c5c2fe82f09fb704bc0b34fd98a6e14d424f434586620d127ebc1af00ee07d27e6c21b1f9926461b2838a9307227c049893e918b129c1a442b79e8e1a1a15ac2b7056a) (ReplayFast.packedGroup 6 0x467a7dac46f140d2abe0308fb491cf100c1fb88e7155d46462128a098c26282282ccf830e213dbe0488185031a11bc06f814502c610941fa892e91db4624557467b843619ea074c0e90e291ee6237869d811a142c1ce469b8c161192072c019014902be5d580e5171e02bc1b58b7881cb0e8482c40afa32e02bc5cf80e516c223b454290590d360ee45e0469b80f200e419b84ad09e20d1c38687131e9a0e541cb835307a60f5c3dc86ba81cb0ecc82c40af815e23b454240af88de3dfc24a847107d200841ce8b8f066a123c00d8fb516f24624557855d178a0fac58a81b101864164057860b08ca04f45d5803500f2039434d869d0cf21c440298f6f14ae0dfc5b048ed87764162473d189173d02be82c88e7155e0ecc5b0919111c502ae05580af0cf1239e8cd919708de46245cf919d11da0f4c473519da33e416423180f70b0a194c325862ea3370ee482cd19d176a11bc8cd88ea8c3b416430e519da33a23ca8d1c47108de45ea8cec8c30ca6192c8ce8630a343194c3258632a33f3fd45d5519d88e216142108baaa33711344714237816208da8ccc3bd0c65465e23888e8a32b08745a25193807e2b628c8c40307f22f148c28b9e8eeb19bc29581a30eea0c9a190c66f06411dd63ba8704a31f034c1f7518d8a02149a8c5c29b059d4626238846f2305461e2db8ff4a30b15747bf518381a60fa28c0c47122ff40ac2db8420a2fb1764210517b867e3eaa539ca731fda29a28bcc60702720bc28bbc30305fa234a89fc4f1095a44fa8bac5550be6097a8b9c4d322cd44ee03c913a9ecb08747b25171858a3d8239bc7370dc945be10e81b8a2db17ec22050c9847643227b2c1431eca06e28b5c20922d312347c44f8f84763e2266bc21f19ad0e5603c84f107291de67c781430ef21a7c7b54fd789e6086c7eb51678536072a8b2c5fd0c5d458e14d827281d31a8407451618c9e191c8afc5890c5d43562d990d4a2bb01dc10981f51f72456e01f81b8a2b32c842ec8b58a2af00dc0188bd4a2ab07f409b82eaa2a7032c12f914f0371431613e90c48e6b1cd41a4515188623ff286fc03f21bd453e36f86bea29b1c441a443df8196155c1ef511fa23e1d6a8a5c4bd0b254526005825ea28f13cc28b51458bb2163a37bc477069101ee12f86df0ded01560d6807b00aa00328a1c485228312542c549c385fa270a89fc3491f2e145289ec5e105a93e3e1fd854d1f1d19ee279867aa27710941cb5139812a11447ad510585b6441289bc55d1fc1446e30c911aa26b125410651339ef20d1a88ec31706320c6c103911d0409231e46982b3118d1ad637486b4a263034413b512f81fa046a4ddc2b3137544b625e862b0b1544ae069800f01f138a62018e288b1b12542c65129801e449e00d80f8a24b0c5c18c831b038a006c13b848f038d448e285808d0419448627b8394a23f11b4058817ca23b123400c81cca23712bc0dc8e631eb544660dc86c5222f1c4c1a35083a10606e288ac4c506ad444e03e84f7072d444603c809493a30bd418189d0a21f1bb4354811aa21b1b0c3ae8572a21715742c5510981ba15a413b51079f2a144a882c003000a07d4370825ea2071b743215101862e0c6c88049b393660ae446f498b85ea262a487c0770129241e16d84f31fad2416483890505ee243a880c083040943fe262805306b943f62318632849b0c6c18a824ca1f70c6c18a8252a1f315747fe50f786320c5416750f580be0712879c30f0be61d5a878c3e50839158e2b38562a1df17cc310506d816241b2876c1390c0e1112875d02f064d43a609282df8be60b7a873c5250c6543962d882ae853316840838298a1c7040c2cc8408a1c31b1c35e50df896a0d223c9c2fd0f25437679c802904c60aaa86dc52b0a851d8e04181b50ec54366228844f141d435e15e81010b360a62643c1470292321a811c4e720454356088841c81b704ac0b040d781b6035c0ca50d3808603d2868c317025e0652867c12f05e143360988399088d42ce08390b2a197012c07c50c98a020822863c12f1fc943162af8590a1871bfc19350c183ee0bc285fc041014942f62f88620a177034413750b98222106a377c6ef0c8542de19f833d088542d60978164a167168414b50b18cce066c28880931f5142be08385a11f6142b613a82aa8e571cac05f50ab8d6605323c9c1250be61e4c0a650a98d4a1ad2853c1e10a8942960238f5ea1471acc30f50a1808e029284fc30f0de21a1416f80ff04ae0aaa84ec68d0e29426e32a8632a13318140ff82f0a0d70c5c83550979da634cc2018ebaa12b010c7decfbd00e5424e3528703064d42466278e1903a2370a847c485092a1642846c5f90415422e25c8590a113067c843c071017d42163588706a10741541a45081825604b4014507f8262059a83ec55d1fcd41ee08f9057017d3f760978fdca0f3191c3278632a0ef1a343b35075814614947ed81670c6604b42fc820d045d41ce2fe8632a0e3034c07c506f8b561982836c533079941ae30082ef0ac7158c33042378a6608da834c1a51fb5419e01c8094a0cb142410650638c0a0bc2830c1bf055a417e32b824885c304942f982e0a0bb140410343258cd20c9482dc62120b31d7c38050578d4a1a4a82ac6c70e29414e7cf868ea0a307ec286504fa04e047a826cf390559412e05883ce8d33))) (q (q (ReplayFast.packedGroup 6 0x1e427883cb08fa11bc232813d012a1a3438a84f587660d1c56243cb88de1b14360868b079511f67d38050851b010c14644679482403c576445780a22b347d380af08ae29241c28b8688af1b1438984a307661dbc5a944078e2a1c3c34683cb9f2a025428b838d827a1a6a1b9c03700720ecc562405180a2296c05781df15b901465c9804300a20a368938f8a80a301e419a9189174202bc146827915ba2c5c0d5803711ce032c35f8679009e01447c58a5a80a311c4029805116fa3fb457d428da3122e8405781910cb22cc41b9827d16922b741558b17035612a401b88e70196155c8a986bf0cf20b6c36f804f160a0974146883115f50dce32586590bca3fd45d74163827e058c5a4821d15b9058e110816286ab0ab4139416384462b0209fc3b900190416280820a8193131c26280ab956e3fb45644057801a015c0068aa3015e02440c2818d08de129c01c834707722ac4055860b02c21192055c70f1f2a129c7ad8223152d015e1d98a9a801b02bc238800d01562a8c5428aa900ae2a7c7f68373151e07645164057956a2aac54d83fd094a00e41a4870d1e9a01e402b839708fa11ec1c9895b0e2e0cd41e5810501920d740298385145903261fe84a500720d243868355019219e2082caab012206140c6816311d9032608283fd094a00e41a487110e9e1d74511847108ce11bc552833f1f562a4c064813f0b3214ba09fc4090e7e1adc09f845680af256c1fe84a500720d24388875d0e1a1c5c19a8a2308e2119c237842508522a9419f8fab152606c42a785710b7216ec3aa84f5071a1d6c39e8a09080e102402b835a941311c44fd495b88e2131c2628a8f1fda2a7a2b8c54f0a5f15c430b8a96815702ac006852f12b646241bb8bb10ca6192c2378b9b07e610941da862d14122eba4adc377170d14be055800d015e14bc8c4895b0662129c01c8a2715f22e0c5cb83f10a9a0d243868b030eaa06ac5664b0388e2131c2628af11fda2daa57cc0af094e46245818b1515f12c0e01c83f122763dec1a44af9a3122cba513c52f015e46245138b8309e213dc5d08b0315f22cbe1c28a4a961b1a8c08f4af9a31208a40ec825104762bca513c0af144e2be452481df15992be61c2852e95b342a408c4a27801a14bc0578a2715c2077c1c28a5e944f11ec055852f12b60fc401c80af094e0d2421287110eba289c1c28ad90ae2185c0ef8a3c95b311bc2738a14944f14bc1c280ab0a5e256c1f8847b007202bc25383490e1a1cbc81580af0b7a16dc3a48abb157a28c413c81d905a60a6c55b495b870a256c56249f788e2131c2628aed1fda2d3a4adc0af125f077c52048f980be0a6c418c23b038914be057852f0e53074c569452f88e22bd47f6842689f311c457a8fed16e1109e807838a87b311c457e8fed17010f56238846f231d0f36068827481570034055803715ad02ae5de80af012202ac1e38377174d02ae05583b516b902ae1ea9189173a153405584a5171601e419a846f07ee0d2438687150d8e1d541ec8ad7084e0f344ad4427841e239a1ecd189173a0cd423883d9071a27da055c471098e131457b8fed16e90036057892f001a02ac5d3838514a6077c56b43d987b219e42138b7500a62e9c1c28a52884f11c47f68af706de014452943d583562b5a1e6c21d168102ae055807901220f1c1ea84f9079a0fc45ac8ac503ba45647fa43cda30a2d541e684a70072289c21344f980f24614212844f16aa0f34253842f8072109e04a83d78d1a1c541a343d5815601e48c28fb5084a2d54253803906921c5434683cd012a052459d43cd959e087459d40aba30a2e0c5c58b53094e00e41f883490e1a1cbc1ea8b93097a02ac1ef8b0d0abe09f42c9842f02922ce2055cb8b230a2e0c1f88039094e0d24386833708e2109c50289f910620f5c1ec80ab170e0dac5b584c506aa1d5433c852f00ee0f3439684f8885f02440c2818d0a4a059c59c8acd043a23e21eac0910a1e0f1a006c0af076a0ddc1bd8367170e461419a8079174e2cbc57c8baf149e2dc425184f1005a014c262913b085e1ca438d835d07aa2b640064b2f962a292a217c7230d1210ba58ac1df159d2be62378425140d2b660d58ad2944f11bc22989630a4a2862497d185012206140c6846f15562a8c0b18aa5084a289c49783f115362a161bb8aa8944f289c55548ed884a23b252bc619152d23b64768a2782922a5a476c46f1275239e254803703711d2621283de885f3e54217474585b63f3a37ac55f01a209f413a442f80f213c489d8397085e0884567442f80f244e21e2c29b1e610e3e25a915a86a7243c84e834a815f2eac057837716c102be5a28ad9096a00fc0578bc1043e4462057cad9096a00fc0579185173e0d4c1f88bb5078a2a148ca911886a70e3c8c98352871f12d456c435397560d2438680af08e210842ec8b2f230a2e7c19b846f140e28144fc883107b20f5c1a98b791fda0dcc57c81d514ad0d4e237835506a619e43aa8075071e13bc1ce8b8e85c3118c0b240af815e2d841bb8baa815f2f144739193232e2f14057854d1ed102be7da8bc509620d24388875d0e1a1b7c38a80af144e11c4233846f173e0cfc7d58b1511da01562a786a109620cc425080c50af215dc0cc812722ea097c12e8451085e0bf408087450e921ba437a86b721ae015417051978b6e) (ReplayFast.packedGroup 6 0x162a240c03f210511e6041820a884f19c42f143c3834a3df219bc54f04b9015e1e18057230a0cdc53e8b9b076613840068ba71ede0e7c5c34337876e015e270833707960f0c02b808506a2109a233c653031a0bba1ecc27b04e50cde04283d908e211bc19b855d07de004c800433787b20cdc05583c3094e00f40428b9b018e2b4c4188a7d1eca2cf21ecc3c300ae0d44270838a866f0f0c02b835109c20e2c19b918516a90cde23380ab018e2b14254803b07b20cdc800808488cf13840068a6f158a0214418892e87b33d9459a43d586ee2b121e1c457078607740f0838514610f0e55e81df070a28da1e0c08304760812042c4e115ea021400683cb14d22adc8c48af3078211e457e83f707e60f5457643c195ea138404283cb001a29a455b918915e612a42338afd0a9a0f0457683d923010f0657e918915e6194c325846f07560f041e18af115ee2bec316919088f3115c0ee8ae8810b021457e846795ea3fd42ec8ae903ba2ada042c0ab08f22bb41ec84a706921c443ae846715e62bd42a6808488f30ddc57a446795ea119c1bb8aec88cf11c40558af5094e0f648c28f7f15fa15248bf43d9807e2ada1eac3c115ed0cde020804514dd03260d587471f721d42055c0c9015611c41ea83d916b245f419b43d9a30a11c41fc8b9b22fa0f621eac0c9230a0f541fc838517350f56055838516b103261ea84a9035602ac02b8333019211c4237846715da2d9c1fd8b55067e3eac1f48f7f1612030c010801b091e152424a839d16a6077c5208fef05163e2412e86e3090208ec27b8afe88cf0f5401d84a90156037c238846f0806402457e833f1f560fa47bf8b1b0186006c247854908ce097414581ca88cf445c37243d581560f54562840315c10f561ea9185159d0f6659281e114950f5605583f915890cde52081e1164102ae1d98377015646145d38401176102ae5d383f51735015e02b84710155015e02b873e810b461c2bb405786de2cdc1b78ac900ae23b42f6405786de0214263848f09c212a402b833700763d948c2876707f213e219bc47108de030c06383ef0ecd0216263849107b20cdc1b78084866f11c4237854d0a9e1d9c7d58478810b2b240d58aef07b21294263848f091a032427084e50cf600341e585ed07aa02143b38b6b066e1d5427b84f11602119c5be467b959219ec577805f07b22b2427286df1412071425284c7091a032411d8b0111f213e65a7837f09f123e601d81ab0662100c3aa84f716d602142f68213069241543a344e5894a1c34272803b09f20dfc5a784030691131e5578ac911f211e4263867b83ba19ea47ccaaf15de017c0c8865904ae23e415581ca91f32abc5778fef208a2b24272803b095208c457788ed0bda08ec580821300ee06e435f8f470dbe07cc23d8a0891db2bbc418c05f0e5f010403944e595de138447644c7955e256a23cc4711061032626280c913ee131c1bb84f88193131426380c908f2100c1fc88f907b111e639784c5098e13e423c83d90bb21392504c28b05362c2c062825c89cb3fd427c4479819200f4239847909c9032626284c709f21cbc239847909c20f2c064918908ae00fc3b383d907ee1396272902a92b72bbc02f916691f346143b3473f83be1cfa476d00f079520c65858fed15cd1d9e2388af31fda2db239fc471148a3fb4519472f898e131433d81dd01911aee32584710cb21794210467b88e22c8c7f68ae88bdb11c453945bb84f23d2a2dcc1d303be28ca2b8c27901a213d602380f8819311c4064447d81060822233c22b0e15115e2ec8ff48797003453183cb077a2ac21e5c00d14c611f454681ab08ce115c55a83cb015e256c25483350d761c4c27a8a9b0a5f00fc1a344f5801a0edc531445788ce115a042c46f010a0e72233c4f109e62a8c3dc8a9088af119c546800d14c602bc22b83b71535115e22b847d874a2a8a22bc3bb035612a44ad8337007e0d1c38687550aae2a4c7a68aab084a0e5c03e8a9103ba074c0ef8a95151e23e451643cb88e211bc2a6854f154a45ec5494373898a17b202cc71700b101465c984251741003600683a300a104fe0a4809480a30034057813f06e60f2c3dc8a9109460e9c54d803900a20d1a1e5c0af027e0dcc00687b915222aac1e584f30436128c01c845688cf4614552445794ae23121b9c13f00ae00343dc80af15720e8456b8373073e2b121b9c4f3043601dc251833100720dcc5709189159e0fc47e98fcd0e1a1c5438782d90e5e1a347ca86f5012a145c55d845107bd101e2288a0680a313cc10d8077007201421b9c33107fa19ec7cb8fd2827f2b7402bc0af00ae04fc55881df03a6296c8078afa827f04fc00680af06e60f2e1cf8a9a86e700dc254834702c70dcc38a413f82c600343dc8057027e00dc05784a90796243c346871503be074c1a3839f08cd0f2e006805702c61ee4048822f07961ee409f86530c960e843198b4112d211bc2288962879713cc3dc813f015e12a41cf83a1080e05241e58b5d0a2e0bf48ae4407806e243c34586c51f4d0f2e3b383738d8e3e9a0b1c00d0f7202bc54887b903be074c51a900f15c504fe11082131609015e1d1800c80a311bc203400d801a015c09f816300a2115c1b9807909e202bc251852f0c16145c3b28713079611f427a452f801a015c09f816300a202bc251837308ae)) (q (ReplayFast.packedGroup 6 0x46e63b88c24a08f411c6c5821b193944be72e8ce90426379a719d12f1c6637c40e88c76a25f44bc60581d3183944be0ef919e85ff0bfc89751b79c5a07446f251b58a8640da3a9c753180d1c2636381b88a871c242a1512180fa448247bc2db11ed46ce6c28217192d364e6678dbd0426391a5e7c211179d36266c98d8507ee3622634c3fd07e231a260ccc19180e074c6394753981a2ffc5e58bdf0ea62fe2656cca103a232b2708c1db03a238428d8c1d51afd46be8d78bcb042e2fda8d7cbcd0426303a5e6cbcd03a62f6a8d6cca103b2323a8d5cdeb03b235e28d4c1bf05a9469e2588df2a34b376c0ec8d74a33f35f40ec8df09fff031c1fc8ffea0ab0e3c792d0550a5d35ee144891b050535be144829b050d30ee2548f2497eb35bc6088c0917ea075c5fd4c11982207740e78c1a9823304461d4d6f9ade07840ea81db1af535be7068d6f03b236c2706c1df03a238328cec4ad094e37c28cdc4a9095e12d477d519789ae3e228cac4d704863e22608c1d318212fae0198f6897cf46545f38beb07ee2fca8cad19508060fe4634519598be0fec62a519387f237828c8c70d1e9a0e5a8c7cdd11ae607645ff4c0f984e074c60751878a9a15e28c0d181189a2ff40e98c12a30346046e081d91ae146060e881df1c2d45fe6e58cfb07f637528bec0f5050d45d661b8dad03a238228afce091d56076461b515d8b0a109a6fdcdfb03b2077c6b54dfb9b1e07446fd5047842a411a729cdd31ca60844760515b84223b428acc03d08063da2815c5692055455e01d8be6a2a712b47d6512fa25e248a873c58909853eae8738faaa27319443248632a25f271417c895696c30af45b0512799a608846e04e4d99aa39341098dc2a233035c1f451179aa20fdc6a151078cde0c9a2a1c66f0a85246e06880f485ff0bfc48d82f311f943c62c285e485ff0bfc17a8954826f400c09b8fe4a1d30cec19c838aa1cf06840ce88aaa107420c17b83031235420e4ed82f512811ace0fb90ce8c4317cc09286b30c41277e13b8286824314dc09085812105048632886490c5e04842c08fd8923f277c17b8303123d277e4a282f513bd433626a8538911f216c44750bd9a024352440c6510c92217623190e68a8f114c2a3485b90b6217417e8880a173160414350ab86c21072854c0a9014e25d284ec3d31a9d216e17b830310b5420e27d90358a42127a815c0dd07d93d961308f6505dd21f62cc887c9fa713cc4624fcd83020ab27e2c0ef02c13ed601f803b1a813e3e49189c505fa27c24e6c2f513990a56080829496f319b44f649f38a0a08324e3c4831f1d24964f9892505fa271a5bacb7916e93eae46d819912453e3e24285389ee3020403f8194809301240524f6f8a0a08227b2c18705553d6e08887b1055d3cde15e8f3697832f043514f378cca0664071856f16c11db6134876c978b0f8c2b54bc1824e1a125dac48f092a14e20bac0e303420c0c22987770e061c1c35286b102e92d86080859b16c12eae38f90e297430aac154810d1f1104de09b820896d7114c5b54b9f86d610725cec4fb0a4d2e4e097826105dd2e3e0d981b7055105d60ba811a97171944324862e970713342764b8184d20bba2dfc6650ade16fa5bec04701e92de619f833b08291ec60db833f0ad2127a3d7c7af0f62127a3eec7db0fba127a5bacf3b08352dc62ae859096db11742234b3d88362cf420a4b6b8c3e1ace359814a88c3118481f4b61a25e16fa5a7c021003602da5a4c111055d041e08384088ddf0b2c2f24299862216843778298968b098414340fd82020af407e8ae68a7f19ac29f4b3d82160fb259bc2611fc92cc6080895a965f111c22081351fc12c96080811a96473d4c08940fd81fa047a306c60d0ead2c8609c813307d92c6e08f80fd0b7d2c5e08882ac95f7441c360416f833a0c0c3bb416d8bc22bea0a8c127215642f20a7c14f02da0542090c6510c92457a08ec12102de04720bac17502952c5620184809617019c0e54b0580d63e22581c5d905ad2c066a287331acd2bf62cd81011f612bee2ec84c295f3017c02e82ae81cb003c072402f805e2ffa579c0d104e52bc62de8f2095df00840524aed81ae0fba573c59b0b811db609782ee8a7f14fc2e0877d0ed92b8e075800b01290cde062833695bb00641044acd890e120c14d91671593006c13b4ac18aae454a55cc19b1f89231625688c4948b16ac522457787e215da558c039068d1de625587788e8f13343a34481896a1202557c4a720692a8e01c8348953f12b47ad49078432241a54bc3131ee114be25a852e94af086c52b4a95807e455a549c5ab21e12a4617e90e8951f117c86647958c0a1e52542c3311fa51e36198878c8ea306bc3a8470b844e1c2a539c46f1e6d29a66bf8cf3080635ca531c4a70edd296e25a83ff0901295e03b84f303e529262588348948b126c24c8f3b00520d8420d4a35808603e2513c5b32171288e26684cf0cc128262af827b0b2127de2698f8e92b7166c14b492f83ee45e247cc131088923b62ff813107c6117c22247678a060e723a3c4fb096e127a39fc45f07d9197632e865708e2043c20d806580ca0652399c3fd08063582372c27902c91b8e2b182748cf7068408d45ed83660cec26e8f908aef10943a4845b09f31d3439944e58a22199c2a143cf815214ac1e744c78abe) (ReplayFast.packedGroup 6 0xf9619d835f021610641f2849ea4bf08c4582514985b645240fa525d83ee092292dcf870a5d08ae280822b08f12d262d98b4896bb2d747f652598c2a15ca817c56107d92cc681780ba8d6b040435a8b30829b049417e814ca17b42f43bf50fd8ce643f292bc485092a164a92ac0a302cd04fe03c813e920f241c7a386bf1f4d494e07691fea0df11c483751d98ac609da8b7c2411f112a8e259916e8e1712d4551417180864762060c23b22d21c2a05dc0bb02e2030235bc31102021ada928cde3080237a2395c0a90e560f3a927c5ad055a0abc13282d6a49b083c12841518a2205425c0c6011701492e2fe8fbea493477c7dd52478906123c2c94add838e07142468adca48b19d41e152298cea48a2921c67320ea0942920c4630c69414e23181688dd706f4053852d0f16414c05f41e780e2139c0de90d703ce1b2c375523f858e2c5a91ec2cb0b5217aa91dc48d092a09d45d05239a056435291bc27905ad424e27381e6997b04740d0909284bb032c12e4b2396460652651cca3042232f291ac223192547a681590f90505469e25391a69e1b123424284ec977b124424484ec9773124c24584ec974f06d48f44b5d9ece3cd25a0ca27160a2c5a596c5a905552bde840816095af00d40a1809495570c5c18c827904dd294e6ae8ef307f23c32055c1a10346215a042cad701562aac529838701092aae5558bbd096602ac042837916ba1dbc38a86c7071d2aae055808503a2076c57b8b2d1503134c7bb40ab9682087410f8a81077a2ee2042c0af03be074c5298085155602ac2408ba706fe2d72555d00f155548ce0d28164a46311343cb47438b4e105239dc7430e7548be1668f7c97832f0408d522d863614dc33044ff8bfe13fc223522b8982162a914c2cb0785428e09c860307d6428a913c1392147181c177454788a6428c2a3505b8972162a27fc33d097a13fa191d05b064542168428322a44b010c7a150498bf61122301c139209117fe2ff8603093d488e00a802501e91c660088718a44311b44fc521f84762c12001c46d08d2000a90ec3fd174913fe27f849ea43719f488a5219807248247bd83468e97482c3a5920ca42f006c07a52158d022cca909c23104a1484610f8f4080071c6c38b87230e1a0e4c0018346a41311b42349208a41f0ff4906c469241913e6234846b0a9a0fcc90784f907b5483e234861307e61152906c61308a9482e236846909e20e4288ac46d08d64452904c0790725481e234846b018e0f723a5cf4d0e9547660698028a0db014c1ac425d8aae09727e5c46323b12b9e27883968f0b02c483641af835e3f2a366c1bd15ce07943668784a2e30c642d4866082f3067c0389170817305e405c52058b5e106a3fec56304e11fc63fe87f10ade26922b0c5650ac21982901c3f31b95377e1fb8ddea403134c0e551ff8ab6156433051f983360c14049814c8c3717c4226861a96570afc33791f8964f03bc07880b28e3f2cac59381948813038c08d871f081147f62d285a3093d40d628d9034a3f719d416683c2a1d7068c8754eaf9d4a3abc1fb8e90a3f3068c03890eba1d602fa813d027220d47d627491f4a3ef17ec2fb864f083e109c2c18b3d06be3e428fac4eb1f211b66273866b014e3dcc36c8a96a3e715f421351f18b4e106a8f7c0f1013e05a28f6c4d90cc13c561f883fd1e2947ae8c99017160147a60d98248a3cf059c096839ca0bf417c15751d387fe357a836c53320da474c11c510388da0c4c29991030471479677b83f51dd1450625e91410a4d478e2ae83e6930f26344a582f3130d464e8c98efca36b14ac8da51e18abe09da8efc483091a149a8eecdf123b7363c10c8dc0a3b3149431a415183360c140498150a3af13f429351d58b0a18d28e9c72d0db503b602b80ae81cf03b400280e6a3a312dc24684fd1f6613b28cec2bf05662332841c2f712853e3e8418f8e9fe312b45584779806a1de20fec1fd1fe1454e25a919ca1d3143c8a94b798cd62de2598c2bd1661412e299904a8edb18043b644618bf6118258bc5b3162d2c1626e8b049527042c5494a8f8c062a3a83ac46320e9264687489909f273e4c75551cfa39e07740eb8d76a39f37940e78e2c91cb0afc16088e4a3773e5c1a14d7983ae07746bc4e0b9c163ac40e98dae9c9b32447264f5b83ce32ce3648702992332cc1118219043e3242659cf5b192a08546594f5b844246ea70acf5b1ecd362604482e301b204ea266c4cd0a7132fe7678e1503a636f218fc11f204e0c7a65bc05f232d1d363a6870e993732d465b8d89042e326c1fb8ca4996f08741088cb707ee32fa8d9cca90286342a66cc3fb19b132d665a91b2a3273c541fc8d66996b084410e8cb499fb33f48c98d0699fb0fdc2018cfca39b384c6db81d31d7d44be77e81d31c49342e67d8d0b03a63512654cca9192e074c66e4e1f9c3e373c0e98ef6a08f411c89751cb858223c229fc59b09ce14fa5eccbc917b205240ef91ac97b346045ec8cad0286340c0e88d14983330648d5d1ab03be074471851c981622a5a8e3c4d7038d47164d782b911b5470e7028c3103a236927e5c4f71f961d422a1c543220d47061309002a37f43542104e0f86ee013260ecc1d1b6646fc6054c1d9c1e46fc0e78c1c9c1f30f40e88e0ea37f076c0ea8d7ca37b31b460b81d3180946ee10d82231b05)))) (q (q (q (ReplayFast.packedGroup 6 0xf86235846907c11fbe0d584af09e243840dc47eb8d0e3d3489d47dd905e4a8485b929d10691f5677283f51a811f4e93e898a8fa33fec0a647cba36e077c0ec8d768f8738740e88dcc8f8312b43b747b78c9e19142f346b98b5218f67e68f7c829b0534421442d83420afc883414d867a0cfc3d587b70f8218ec31e866f0cce02f442587e9014e1efc8448071251a1a546328c630d72048c216814d10751f063d587c10f5620940548b2b0f7d1f0619d83390716138405e87e90a5a029c2a287730d2e42243df47b7833e1efa3dac42522251ebe03e84f723211eb618e825488cf407477a8d5f07f23c3a0bcc64f0c5d053619e833f209102f640e8467017a05343fb828b02f21eac3d687af0f961f543e886670fdd1ebe3d5828b003e12448fd824b1ff6072c3d78bbd0912125c2938e330932122424b8491109614443ee47af977a007c14584910396122424b85270202067c427884d00e20ae471991810b36199430a8b1a8f5b05e43d691fb0f821f0c24c801f0912125c248824b0a4e1ebc7fd81cb177a21423c9c83f02c105e623187ad0f56067c33984630f961f443f5922f00e21f4c0a8c66b0f69053605e881d08ce1eac0a6879302f219cc0a882c70fd63df20bcc33b067e1edc86a82c710861fcc40087cb104247ec0bc882890031fcc3f7c19f00e21fba3f9c6630cce0f0c3ea47ef8f6a1f3c8fd88468fd706943e747b7833e1f24400880f23f62034332807110161ed6054852b09ce3fca3c9c81d08ce02f40a687930f6e02f43e7881d058e119c24c84890046125c24891fb0786092c32386450a4e3d9410587b50fba12642448339067e39342c58c9b11c51ed624c848902be162c144414d829a1ed23e3c2a303951e4e23187ac82a3118c3e4414d8f560cec19f87c70fde1fac86a87f3029a48a44d2414d80e2040c054819f058a41ea05ec81d08ce46b412592a30f56024c0cd844b067a0cfc0a88827109e02a405e86910d5647e40a68127102e180c41e41518f56024c0cd844b02a21e4c41588190152049417c8fde8f27024c0cd86670a221e4c858881082a30cfc19e86030f56112c421884b1076199c0a851ad903a1eac94f92ab027a008c00b80a50932122424b84910fba0ca49534cada35a077c65652a79ff64a9c049867317962f3c11d87f7179a48bc5de52ab827a008c00b80a50ce61eac24c8489092e12447be817f1ff61f743df809300e22f445e787f70572082c59b8808a53f092c40e528d86760cfc080810323d7202486a8838a01305fc7be44678f562074233929e95fb211c33588428fb338cc60c86192301119e233849d0496007c248833b067e0f0c33a8bbd0fb2072c86a833906763fec210838a8fb320cc5de90b71ff61f6241fc12f04ed12760d2832e88cf092c195846715fa0b2c24e883e95fb1264013801f0912124400b883f03960b1c07c8591251a05a241fc1a50046125c41f816902ca0624097820b049219441de90fc907f008c24b849920121654863820b004e005c07c827f0c6a18c41de86510fe33cac12444679066092c85b81a50636126401380170fe2402441f812f02ca1654233909501f247ec5de87d98912125c293884b0fb2210c428c5111c6520fe0d28499004e005c13b91eb02ca20fc8fd80f8907f20cc5de8489092e149c85b8ffb107e1f647198511102e0bec8c047d98fb2113460c483f909e2064415883f10a21f0c407852b0cd60c3c094846d015217d40cf8afca3d7122424b852709320ce419e91eb23f6162c1438153078d47ae24488330932009c00b859301f20ce419f8bef1a1e07440e98be7070e47aa804c1a50932009c0118497002e0b1c07c929702ca0624097820b04ea417a3f8c833065642dc0d2831b0932009c00f8489092e0ce42488017067e090c0e582a305960b1c07c858b0fe20594804812f0c12198294fc81d0046005c94f824b01494aa60388c66a53f4a7c3e74bcf97a62f3c5e5529fa53e4a9e03887bea53f3fec0138017253d4a96335817989ce05e2951c4990912125c24887dca5430cf419f916ca53f03d45e450b1815214ac858529d8f9e114c419529b9d923b541f88ebea5330cf419f85fb08ba110294bc1870302059294ac18304914a4e78883f91ac1397e7858eef07ee3c6a31bc6371dae392410a8dbe8c6f397c31b8deca5230ce419f8f0b1dde0fe46ac4e5f8422087c72f528f81460f1a85bc131216d4a361de8634a5173f942fe827d0c614a2619d833f0202040c41646e585e20bac32286e507854a1e1308b2c905b200c86a882ca50b03e40b2528381f205a28cac2cb0b520c6415582a9032204348ca8660a50304ac0778164a4ff15941f3527d860624124c5c98b120925164a282c5115d10f6330843d205d49ee2c385e8a4f3098416b50ef85ee43ba045c08b073949de27d84fd0cc149d61af8e158b663852939c4bd0aba164a938c5230a3a127a928c27f05ad420e33885ea93bb494467f49258b0e130a48ec9252106247418189dca1070bd4841458d890a1632937cdcd1bba0fe467f526d8216498a935c55d07d9466e32b86490bd5454e8cd91531ba6128c6e852698afa160c24f52679bca16f46f44af195e23c7291ec675247945962d385b305a53c8633991649abb35742018f2089b313642d38364a4cb034c51a52638b4e1062930c03d068d) (ReplayFast.packedGroup 6 0x1c140398bb90f41183e18681b70c1e0a023d1c5fb1f7d122e3d681b5003a005442087f50a8a01cc24588451772139c613448b891606cc24981b51bf613b42a287a300e21eca186c30d0f5b00943cbc23104a51da62ab910515811c160db81b30e091d660d2907e8e0b0b2c370430d8f521ef403888490fea151442287a9003a0054420866700e61ef40cf8bb903662fd41588025036e139c7b08c1b106e06f45a4880685e701cc60940bfa426009600e801500e602fc40d80250916124c3d084ed0a8a1fd205fc0bf041e1eb205fc30d004a208c23687a90152068c420866f206e1c1c37f87050d2e1cb43b480be804b1f9c3ac8813004a206c17982f705ea1f6c42487970f9900963f387591026092c3ed82f905f61f3401288488f57473c7c947a583aa35da2a2d1fb0f490f3e2738544804b1f9c3398463093a00941e783bd1e5605a45d3827f05851e9e5a484208f4b06dc166922305010f3e0d981b508c6127487e86350ca209fc1248189246500963f383cf0eb21e943d584630fce009400a87a7077a4a0a3d5c7d70fda0be43e247a7804a06cc0da8015034a118c7df86510492062494247a58fae1fb417d87f88f4306cc8c043cf84961f9a05fc0bf036e06cc0da852b079e436c81e903b0a8a0ccc27084a309c607646fd8d6d035e154c2aa87568f2f06cc0da84631102028c3f8478f815243aa3c4c7cd05ea204a3bece0903a63aaa3adc1a3220d1d660db81b505d60bb40c48651174d1cf66568bcd17951cee0c782488d6f068c8da467b8e761e5a192c5f306491996292822e8c37028c117460f893a488a08bc19f00e2045a2f8c535049116fe16383c28b4b193c323900905dd1666810828688fb0bbc175850908f914ce11d824e893317142e88660892f0ffc1fc8ea68923195c32485e2889f169426f43c98b2a0bba1aac03311890cfe22784531431049e17e8992804f06740cd888a803f26741818908802f1eac00b881d0f7e06849468843003e441c38186a500e2047a00bc127003e009c00b87bf0fee20cc16691fb0f9e03d47fd87ab01c601c45f1433d8cde32f219dc1a1204e19ea19ccdad1d5a085471e414d87062fd2094c5a11059007e3df8ffb003e053205ec67121e1007e158801f017a0afc40e40bd824e0c7433a80bd02510c3e0c08f7c803f0ac409382bf017a2074922801f0fc6049c20f87a105721ffc40287a510061f843e4846b020601c4053812501c62b62161c6510c61007e15f801e82533df40c0901f0045007e15880bd103a049c33a83c3003e3df40c082b9203e200c011c5a90559007e1588023024e207433a80bd067e0cf43018027003e0ce4248801701ea1fdc7be853308ca06043ee87cf01c635446a183f71e2617549499287039a075c6894023824e207433a80bd0932009c01184970bfa3df40bf818105e20bbc10482290fa2407c31785c50b0a0d52093c7bf067604a44238833102a20a4946929910761eac0cf884d024e207433982c307920ac415e8f7d10121fdc0bf8b368587049c05e8129102a0cec01184970f9e206435b830e824f1eac42687bf033e0cec94c883b025220542fe928d108e20a4419866d05861fdc1e487cf1726202409390c2879311a41e445338f9e113c41d4489877218c21e4c0e317810cee42585331066211c2b78665104a11b424c84890b1604a419d833d067e2054414884f0c0620ec226861b0e7a1e2458d83c90b320ee47844533906604a419e833f0a66113441345338c1e20cc423856f0cca20942368129067a0cfc40a8829109e180c41d85f10c3e1e3c3c4877d163616fc29987e9058202f2307c833108e2094236860f0fa21d6c414875910111d6e19d833f237d1cf678083b91e05166619c833d067e3b8c78283f71e0d0c3e1048fdc82df193c3184129825205bc3e74129861e42dc094430f9066117c2cc88470e7a17cc187883b101211a43acc843109e199441087590efa16fc15e87be8e7b0cec19f90d508421f422ccc73d109505be39e884b0eb61eec3ad8599108e19942f98125061e0664944816f0fca207c236883482df4a240cc8847017a207c0b7846d0e0e1e9c0be475b85fa211c09e849909121cf42c580270672005c19f856f01ea3b2a39ed29902511ade19c833d0a4a4a3a2fac1a1220d1666423833b067e1662094c84310762bf4187884706760cfc23485f50252213c41988210eb61cf435b880921aa20e41e990e30f7d1ade2348afd1042211c42786430f5621343df819f0d6d20b61e981068b3316642cd882c8dcb069409786e4824f1eac426846910521b9c342812712b604a412b90c71029049e3e788290f56049c42686848fc70c3c18987e28f4306640cf87a096370cf419f875721e617c4413498b858a2692428c2610501213e19d833f0b32166c8f5416f858605ba426c0a9104920fe17e9018907b05fc17848358a66447a417c0a302d120ae2fe863084bf155c12f4829861a0c4c05e87e8904f20ec3018814904314ac41247a781521e9a40cc4630f9d205e0cf80710dd520462d485e6901f36d47218213199520360ce81270295202e0c68660900308846de4735807e12d439a47dd86720cfc3ee929107ea0ffc77247dd86720cf419f8d411a9a353c6ac842507e21f7239ac7350e911b862d482a884bf032c16d825f0dc23f3a3f9c12f05d5)) (q (ReplayFast.packedGroup 6 0x1c54363838f043a28f240ac7e51456058c02b871f0019204e20183f914be4614525476d958a129c7ff8acf230a468c570880915751c7e2f08ff482c7293c569803100a2021438f84b507760ee41a38a7d02c62eba38fc051010a0ecc5ac46bb9462290401f876c832708ec1174191890e13b20c6cacf23122a320c2c20f04a9015e0c281910326063438f8383015e015c35d480b83be02ba404c4b11c51201e1c185e6900b297c52583f71481200e1d98a4080af015c0ec81d7146d1f9602883bb01091ee680982ae81d70314075476d94823da452f47698042082a32fc05107660212329c5d706a712e4845848f09d9086e10d83528c5b40940e54457842a451a212c2db0ed1101e3e9847b11890f2e11d822704a103ae01e80eb18ea0d1217fc54d0a9e0bfc56743a98a9e1f4a180c57908f63d0217fd1a31575014618083cb070a014417f4301879601440768729015d0bfe07683a9015d01461e584b9080e01442eb8a0906020f2c8c2847108420e8c4014051884a0bfc32581851efa278c02881bb0cb20644156838708ae28dc0e88abc88af0b044dd4407900a101a028c38700a228cc1e584b92026109617f83cb0762101a028c2ff0796101c02883b18b0a2662028c425079612e4028865f0ca6064432586590762431415584570fca072c2dcc00f242d115e57481db156d0ec60c98191030a06341c183b11552045438f4425879612e42eb84710842404c57a43b185fe238a1d4c1bb0b7207645184301880e112c329864b076a18ca17fc653080e192c2258633079646141d48807080e0f2c8c283a91676149425e80510896194c3258185031a0ffc5528b9b08ae3df41d882ff25160bbc07d90c5060229e21d8c64b030a101c1e5918507520ffc5528b9b08ae3df42928b3b00a2194c0c680d105de0bfa1d4c3b507ea0fc41d484070a4a01442378b3516a6109456283b1077a29ba1d8c21d029223ea1d4c4070a4a0f2c0288653031a1ee41d883a905e22bfc59a8a9b14de1bd410b814911ee2c221e5c64b0ca6112c20383cb0c59101e028876d080e283a3b6c46f067e1db422689408edb11bc19f893a87971db440988092312202c20083ca90172ad41ff880a90270fcc1f8880b876a2d9a404cba307fa201e1da8b548edb112c329864b080e18c4507440780a224c423784068b7f02a429585111f510f2e55483cb156a0ff41be8a9a879315242a6854f1efe2c3a180c5d500190bee2f082d680a30634225818502ce028c237805106020bec1db83a5166a201c59c430188e211bc4b0896307a6257217dc80900a2202c2258185031a0594329830105f60f24212844d102a273c3dc90ce8793194c325818d08de26844f589d50b7e0f0c3b683c880a320242258185031a05948c4816701462cec40983a5077a014430c8969043e2b3a409c64b08de258c50c83010c2e26844f58813174520560c6844b030a059c051895d02ca192c59c861706022e5c4cc89e3102709fc1e1480b88e211bc5098a1907a6283a404c44b030a06340b386530c964662403c42507e2281a402c44b2341200e5698b5916222e6c2a28b8688a311444d347ff87da15742fb86308b4b45dc45282f7114d041e2d08106861f0b1c2d28f650556191418747f98cea0c3c59647f78a4a47523fac5190a3e1eb23f8c0111f351fae0208fbc8b0f161c2bf849e89ef034413e80f8827f13dc3f5813e8fa712c41fe861320b20d2a3d7c7af0a5d042e3e9810b082d1146485845113411fb625c859280d312dc293406580d201923f4c4eb09d2127a3f3c1390c0e43b41f582ee8fcb06ec7f584d301d91f8e12590748fc338dc6cb82151cd51f761de81688fb70a8c2da42958dd20a523ebc09d012e183a3e9c415144e16ac13944938926134c268806d00511f462fd862e8f9f43b41d786028f9b195c32485e48cf7134c0d984b90b9e3d8c8ff8509093d135626a91ec825319ec0944017802e49a23e4c01724e11f1600b90348243005c0904171802e05c227fc01709fd17fe00b85fe8f7f005c57b47bd802e42023ddc01723e91ece00b91f68f5b005c8fe47a9802e2c9a3d0c01720991d1e00b87468f3f005c86e4763802e1d8a3c4c0171fb11dee00b89b08e6b005c3bd4705802e3eda0b5c01702d51ad600b8f908ccb005c7ab4621802e3ce2307c0171e7500a600b8028893f005c24f45a39bf6303c5fb431f83420c7a2cfc18b101515161f887348a6319a48774513863a1f4a265c6752329122e87d9252817f02fc608430d85924a1a179c5fb16d90b7601b8aa2853312d48d3425b8452432212cc5a323e507be0688aaa8167005c118802501650156234805483db0bf431041a988d60a6205fc1db1c1902b60958fc4803b3e7c3c54015804a0054118830d0f5a06949214015836e06d41869003004a0c4c0d9848b002a02b400e88130f9a1ea416e82db033606f405387f515ca151442286b50f79007600e881a815b0074403881b0fea0b1c307401d802a06dc0da830d20061e2200ac0bf0e0a201c2458025036e06d41869003102607b433287a103de1e7c107860b003a06cc00a822d037a37fc6b88e1904b6096417984af004a06f40d481df006206e435f86c10cf21d547ca80ad00a614c42cf8513152e1b7426547a1804a06cc0de8ca68ccb0c340da80910cc91c163d6801d002a) (ReplayFast.packedGroup 6 0x6e26b2c1db039e305a1bed0fb06f91fbe19a87ee92c711344b14d5f9c0a074c7454d5d802a059c0b480430f79312e6df8c4b03be3b5264fcc9f042e363265dc21d042232ea6abce871b5a08746624d51830e023c3104cab843a339c0e98caa9a9b46048d78dfb042e32b269fc28707d6119a689c2e701b209da674ccc31b4a084c71d4cd19c9233441098dbe9973364c6748cb904223272674c217043a362a671ce87198a085c71e4a31946202ba664c4bd18e9328e05891028f271e4c1434c9b98723ac40ef8dae990b045407a4c758c96162a631c03d18f5304660889a4952f16bc54b4c299c0e369c0e98e949837075c0ee8d7298230b1416088be863f040c18f4c0f9bf2074c7284c01862e02ba5fbd1db043e476c10a8e4a97472e8c6054b6796ce35f25c3cb87042a087c6fb4ba3974630a25e6ce3b1b4a08547464bc5855a49e41574bc197822fdc10c8bfc9783085410f8c20977b04545be4bb18c420b525d7d1a518012eae7268ca3042e08746c84827993a209c6674ba78906123c2c54ba38422313a5cdd15b1cb92e5e16282bf124d2e4e307862116212e1e6b582191ae12db672082111d192d9e6fe82111c312d6628480ec96ab31bc0ed8de6904b3b444128de696a7472c46d4b3b843a332259cc21f0442330a174c319022216cc05782e901d92cd66f281e118092c9e8c08e33043e088c6568bca964743ec1be81c6963718842374b11899e16d2587c5a5115d2c2603687bc95ff192c238828695fb067c4304af794960aaa57ac101221e435a549c08904150f9652283e51525181630286010fd12bb625b8ad895d312847bb45c18cd61702572c4b1096a43a46fa4ae38cae19242f34ae18f5a178a56cc71f0a4d2b4e38f8608959f137c24f458d897a16342934ac58a3e14645254a31803228c2560c5611fc12436049890c8ddf19d43774abd902a071255dca4b01d92ade1be81ca956b0a8c0764aab8806340a085c68302152aa61ff8804954b20142018f1289fb13f4300849e954741bc2d7849e953712541054a9786be137a546c44d13d529f62ff8bc494f30fe42018ce294df1584533c0d71fc1297e6418c8d07ee3212527c40308023bba525c5b10b5a127a520c20b092a09da283c50701d928f66ae8ef2946f171c2e980ec9467140424f4a318042044a516cdcd19fe0ffc6f14a2b9b4e36bc1ff8cf6944b11c42ca4a238b9a177c0764a19810e02da2dece871d9e16f476949bb9d9a0ffc69949b18f5a17924c9c6310c9e137c35a497391ee193c05e4961810611f410247c789b61f1a47dc3fd1db5212e4258526854b43ec23882a50e3e127a47bc585119319c431748a58c9e19142f2415d82ba055c057438d81060e34850484f834e02ba426c4b707ab1774809438d81060e340ac806707a9212e3d682fe8f6b493c16a47499b0636fc6dc8d971b7637141fe87b51e7e1d22424c0d10051211e43a885301c6216234fc0350d3e1a2c571484581aa044a421c1451bc5210625784b31ad120ee2388272907325cc4f091c9135d0e76283839c887f10fc2cf483785d2082a41acf5b064d20ce2ff8446905b0ba410648298bf604ea413c21f104b08746744821826600a240fd17920552076038819f057e413c3ad430f84c20c3a40dc789103302cc124481580ce018c057481381ba15a48b1480b80ba016c1c64809804203e2402c8051012355c1fe8d3e90130fc41f98d48900b445c6b24803811202ba377c5a90ddd1ff60d2902c8e6b12dc39a91d68fd712f492b85268fcb169c20f85ea80cb0dbc1c2841a801b0034032476d801a3ef23b1c00d0fd519ee006867a89ab003426a4499801a1262394c00d0ff91c7e0069276887b003421e470b801a40ba382c00d16451b8e0068f5c8d7700348ec4665801a48b2330c00d2231197e00686e28cb300347b84561801a1582325c00d23fd158e00691d0899300348b844a1801a288a238c00d0ac511be00690d087ab00343b140d7801a035a1e8c00d21290f26006906a871b0034464437d801a3faa19bc00d1f650bfe0068704832b00347b1418d801a1992079c00d01e504560068f5281db003433040af801a0652042c19d05ea421480d4057801a15845764055801a054c0794051801a06cc31186270a323fac24f400d80ae04541c380af00aa2e6c00680510e5203b2028c18d176100360288085001a0eec53e418d831a0fdc2538aaf0e2a1c44350875d06f9015602b8115070e02bc512818d00de11c423783d1230a46248d18bb115522c4401e8403155e0bfc2a7870d0e2a1c448ac86df0d421d742de8055066e1284080819914222eac08f437d831a100c01e8051010a11bc7b5838d230d0bfe0c6918523462ec44048b10831b197c08a8b5882c713243aa4115870a015e08a8a4f1fea058c2db811500ae0ac4325865914be17941be8a41031a46248d18a2d079245620c6c11514be292c402854d0d75045602b81db0229058e08a8383015e074c076411595a628c402b8ff502c604541bb85b7158a1db405785d515c20bfc8ac41639fea16dc518818d02c602bc2ea837d15c22b1417f83f717d5058e51881e100af058c38583d50fca1c2c5338a3102c6015c38f85b70bc217640068ae105fe100c5f5471f9fea058a385c70b02c6015c38f880a8e1701440428803102a1f9451588130e16))) (q (q (ReplayFast.packedGroup 6 0x198e3cc8f8e89233c4c8609109050d09661b78385002a0e1c783849104b2198c16785a9084e160c12989c38b52270a331c5851e2623da18fc31f11c5124624889991e0212447838663226e0e147808a3506f60b3c107838704a63dac3ea4d419a82353c1f88d58937726ec75d4f6b8ba616a41dd822f0476402c0fb85a11f1e32fa331c2cf0b520e141c382b10bc6198c03788771f7a02a44cb449189223fe41c28ff3070e09fc8078f1306f6083c12986b320363c147048e1d9c3a37340e98ef08923094c1bd83871e0e24941b783851e020054248857f0f1228dc7b585090476113c2c3449184a6083c78084911a7e3dac0fb901b8eee24da7b5cfff045d3c1e1c28015070e094c783851b0a422482783cf011e0e28d41298229045a083c1dc81692036174c939914b1fa2192c121838506f60e1c7b587d58faa3c1280dcf01146a0ee4107838506f640227b5c825197d3c1e12982291e0e0e147808387008609fc80780b309220922783c38506f63c04158806f0772083c7828f071a7e44dc3ea4f07912a282c73389e30f1e27e23ead26f20aa1f52677c3f51dc9279e10e8cee93a3449c76c49c38f123daa48cc4951e0d209e77b84811bd520964e889191386279a400c8251002209a48fc91d09ce247a80cc5070b153ae65f790551d7a34c41fa8eb8a01707dc11f823b0cbe0aba804c9dd13312b3e72e822f1ade08f45674fff808220c440c49d193a224627fdc8a105ee221267eccfd22fd3fde418825304aa3c043f880150082089c31080b3249e1e241244af984a6095416a8015201e2be47fb81fb14952b3e3c4824903f6292c5674ff79e021fc400a8043201e09e431080b320bd3bb612a8253002a148c28e8a4b1dda0a1c6b782650f12137c3e44ff58a4a09524dbc101136d3fce021815b02aa1db27f5ca0d09ce282a3c0c41f144d1b2e84984e70d961e042e04fdf91fa04944aa4fd9883e47c2400c223100132462f185610fd12eae6488baa9f9b12347f785f09f8b12dc274884a939b0c0c4e64f6b9ed60bfa7dec87721d6263a7dbc1d31c453ece6c2825f1b913ade7378ee51dc2097c7274e678cce283a6a1ce6704ba3ae266dcd4319b6051c6414927923e249a6a1c1490286350a075cc951b2e33e46db80eb1b7d1a7e75b8d311d7a39146668751028a1a7c3694f9b9e7206e272ec26521712aee313862315750c7e502831f13c516860c38e5c881333fc82a8d4087a716841e984089ebb3d744d24f93a47210827c8c2c50572254a735c03d2065035606a8e6a95532a5c35a4aa5822a03e2402caa5100a10045544f7f8cb619342f24f5d858a3d727b8c4bd0e3e188c29340eb828a03aa7b5c1c1089d10fe21f8e289293252415f88b0980318e468040d981b2035460082709e07199c29581a8960307043e4473396021ccc7814df78ce637da570cae10b26141e5da864a8a07140c2834f659eee19cc31184a09ec7132455b492184b21e244904f618a12141451b4f5d857622f279cc03f1e711cce580873307fe3c8a7adc6710c612aee18c8aba91a30afc15988d099cb33940a18d589eaf44d413b479f8b521e7a7a9c8f1057226fa79fc58715c53cee0c8905a9c871424721820a9e3f3bc46ad84031e3d318e01c8c629e7300dc01d8c829e2f04bc71b4f138c9e19142f14f0982861a7a0c8c48f032126b61f88f0e8ae715242b948cb919626b415c88e282eb27b449e88ef02ea2872704d05507fa37a249bcebb20aa36f2490c6711c11246648c893705ee2482783c4870a4d3c1677790551bc52916522900b0f913c0e77e84011ded07b622981ec978b193c5e24f0180263fda4eec9dd20aa3b42776d00f15f137966f284811de12be63f8804300e61e8491b8af89cbb06040b0438da23a0e32405c0191015014628f8050827f085c09f47bf802a1efa204c1990811115e25784568243005409047b38f761eca10dc039043518063008e5c87b3157c1ec482b8ce620aa3fcc2cb0ff1344e2b38d129dcf005424f4ee388d642ba2a3c1990a8d1b3615d86cc8813040c20445638cd6408a19ad275144d06be19a81ae89f713ec2b1479f971e1e7a1a2c77f03821ec2074c03d01d20d12768ceef1dea10046a04737931e0afc46143df87be1cdc12e4af795ee06cc1534aa987ea2aa47764ea7891a00647c44b5396a60afc16289ee8f432e3c3d04e6b81b202ba70bc2bf0b4a385a72ec26905d9232e15f82b31195385e15f8e1711b1392613382ea930b263c46189a71312068417b83238cd20c8a3bbca0f139e0bdc4f1461d8cd218743bb4127824e2612721c2e5050d390630784189c773c5c6f181df18d51f463e8813a9c6f02241064aa59e262a9477388049c53035c3854e1785ea2c3a706c5a721052a4612b8a9095472a8c0764e098f5a2b8431180ec9bff15741434dfd9b7a120475d4ad382622b4a47fc8ff12bd06760ce83269bf72c145fa4df78bf603b26dcc0ef01e200a23e5c7cb23792b4e0c5859f025e2b4a6c8cbfd20aa3102609cc1303b607546b84c1397fa073c6094c4d9b22364c6e081db1899364e0ee81e117f936467458da503be30c26afcd5f1b4a35c40eb8dc09abf357c0ee81cf1c2d360e20183fb1d7135de5f28d0903a233e247fc8b701c623fa6b9cc5504ba30b228ac4ad237614526b5cdad1d56077c61b4afb95f6) (ReplayFast.packedGroup 6 0x5a444a8071179224c280ccdd7240635fa772c81f100a03dc7ed90ba9aff30346f981d91afd37860ef8c2e9baf0ff41f88de09b172c843cc425f9bba362c6eb825f1b35382601c814914890b7682a8e1f225e473465482dd0c2e05243618d878df20c2a570c2cd04b12916487809500f2361a34fcde920aa3bd232dc9a712160bf44c442738c9e195c32d8aa281b30364139440984b21a7c36c838505960a34116820f0a4a0ee42c78169081224dc78289dd028e242236cc2c704b11a7e12c838500de0ac418a83290db2037c02183d11e021fc47fc828d030e0554098827f049600541078a4507d23c1434f89339c123bd4480c3f31dc91a7e471811d0d463e7c34f46d9849643d41958387070a240416686d8903f207c88446d984960c54116820f0a4a148c1dc81690db240644ee46d98db2244665f8c871e09240657082d28db324d4499891112021b6442f4ae184960cac18a8387070a005429285230a3a2b82811c4d5093d40766df8cf9028a32526ffd02b1bfe0fb280bc4e71dd1402e0ee81db20aa316a66cccd920aa3fee5e58ff783c232827e2c2c111593e4608885b313ea435266cccdd03c22f52414c1c706fa17f487d81c7038a2af41be8019003620a2577c1db03c237aa547d193202e354c1fb8d4494f324c40498894906f022441b47698a120b943b486ba889317fc2244a5f86d601b2476ca5f14f2336467048df951e23b424f43c98792237c5774ea78d6a18ba401c08710052bbe1e48ea68027004c57746598cb242827c2c0d10cbd3c76652905519c126a60b283bb02c1231e46382bf057226a2673c2e519cd2e8e5e08ba29dbf2fb42018c709d8f3fec4454b59a2022d6423c4d51831e354272dc64f09bd2f36019803f17f528d651a8ff71799391e74a8c3303be369a4f2c09d012e1e82472c8e511c60b144f24d6b8ac20f9a587ced31d760fdc76348df83fe127a46cc28322620a2205bc0b7022916962d28b0f11be0bd446c49b38036408a468c8d11365339e284860899c7104c533436186c201b2612cc2517a131b61b6806c984b331c0ef8c92982f36c482a8e9483af075c59a4b79869e35ea0ebc37903ae2d54602905518ad2b3e6d690551d2127d621f80ae91673e4445b82bb1165122e250849e83af075c2458acf16f217a493d8585231a0ef44fa4b79959e122c5bc81d7040e305c65c4b798916075c5bc8ace982f43ec7c28ae30f6e2de480e825496f343ec7c28ae3002a402c2808fc48f4b292c15641d78916075c10387a518da27d64fa8ce303c2339c76782171cb5075e63681d68f4b0ef43d241d7a2be075c5bc8c168f4b31b424587a5040e2e6a3d2cd6b0f4a3c7463781df1bcd1e9665f8c25197e087c3d24c6d9772064487d848b159e12dc9248fbb0e8e404c26782550ce60cbc25081811ee217f415682890506034435d4acf90022b3c5cd83cb1ac9075e0eb81d518d92de60f081d51c592cd66b58b3503ba2de25cdcedf1736087c10a8e469dbf3b7c6f350279aca45d2753d063093d081e11d8add049e0c3c1038ea704090a960e082a495bb08ec56e5023803204ec40a502183020cba80fca4b0551407633a91fb09920394900500b84aa19d47be929504a120f641e86ba9fef086410f8d809f7b129c2568eb29f6b146424f4f858972170c2e7858515b13e06101825096db1fa4282850903292cee38c90a0946b2db46d9457b8af628d459d8db29edf06241244f6b84760942783c2171b013bce06a82769ddb1c641054ee180e2067c0a84b39857623322bdca35167248d22bac19b10ad11de2bd84770ae92d5645a807110d1122e461848b131611fc6b5901322e925fe24e8254928f020c299c23f1edd122e29985e923363f546b58bf5128e00540dd897f1e6a22f41c58675098217ac24582510f5a08ec2c98519076e411a4bfd23d04a914ce4a6853316aa22fe46182b9130122f64bf88bf056622f24bfc2bf057225fa5aac94d0a66359487d85a904aa19d42f38251037e090c11d8f631ee22d545e081db1dbf362c10c8dbc8a6713a427591751b5a14cc7a7823b1dbd14ce0d98dad0b5214cc770824304a13b862e790fb05fe2b6456745338b52179c33a85331dbf3e0471e4de5916201c44324d659aca3792746ce111b6939be821801b24751fb62e785c30fd92c2e7b38f35082a105c26d8b0a9c0b074470247ed85fe192c3f645418a2215024a4c98b1161251e4a486750992251a6f2c7a5180934fe5fd8c31043e30f24a3c8b10572251a612c21f18092de60ed8c6c95f3035413a4acf9f0a36b251accc31b4a088474649f597ae312410b8c24931b46cc8e6491f991e050c679431f923a247c273831e924f24c44f182f5139d1fbe883832716f2286a34fc9b912ee27e48e48a0a898b262417b89a689231814176431f924e272417e89f4803f007c4c6425984b20c6c129425984aa096416b838506de0b54513820f06f63c041c3831f24a209ec89b8491041e0dec1c383851fd63792248d26f0faa3ed482a83b907423b7c7788ef31dca3b8473784c50aae1fba18fc253070a0dbc16a8a2705ae0dec00a8387056201bc77684c315f23fdc5a28d3f159e1ddc18f40eb904a03ac82a869e84b30e1c1bd838504b2169c1b78781082a0b3c20d8187030200543f88b7500860104129915d0922083c13d8161126e)) (q (ReplayFast.packedGroup 6 0x2160428295133103ce07983fd120103ce4d68ef4810b05d40428565052a03cc11482cf05ae0c6416e8d010536119c07b80d107a608b479582cf0812005411484c50f9609ac3a3902e87a719c47ad8fdd0ca2197a16ec565045214942a187f309890a560ba80f3081208b410782b107a60b7412b827902d2149421e82c902d2278c50588e30e0224c44dc85f5203a2f2438181d1052910f616a8261104a37f216ec3d301e60a1c06f852505620b721e9c08502ea0f4c13c8ed107fa474a1e9c08502ea03cc11482870a4a0f4c07780f1087a0b2435b866302ea102410790488cc743ec79a8175010a03cc204820f0716213433146b78452083c0798175010a0f4c1168f2f081247c479a9048887b08b411480f302ea02141e98f2b002a0b5433b843d01e60b541148175010a0f4c1168f2f08121adc8728fbb0f951ade07982d5063219dc0ba8085041e198e4998ac10486094a21ec3191ece16cc5138b4900d6072401487bd087a023a1e9c3d30acb3b4c1fe8eba810b15944cc856501e608a4116820f0cc602140b482790fe614943bb4085841e159433180f3010a1adc380c9e312620c0c50746b7924e17f41308f5b05a9198e6df84811d79021615882291f560a1c06f89e3141624c4883866f0e0e021435889cf22f2400c5038a0f060620322b2c22902ea397c2988ecd01e614942b284c5898a263a2b2c22d0d6e05d472f84090cc60b24380822d02d2034c7f383e90aca0e8c81f47019e5e47c479a836d0f95198e2048c6b1bc638ec0e884b70cc51ade11481751cbe14c476680f30a4a3e3a298d179205614c2331d0131c55150e48584530a4a269a298c2ed05d6159459041758a4a05d2094c8cd11d6235409488e885f7139c7b94175802a148c28e8663149605d411480f3045a05a417d85430fe643ec06f87f70812143c1588253037e070412187c911360b5c21086771eaa47bc53e85610f7a059c0cb87490fde1e9c38086b70ebe312c6338531103a3b1a3a4c8db11161d24954489b802a0ac41648a230bde17fc4c787a7089a26123d3c8f3143a228419ec0710679113622689a08cc705d411480f3045a05a417d85430fe61fdc20482d50bbe05a416780ef227a06ec87d850f0562094c1218a230bde0e8c20f8ac10cc624ec3d386b71896319c76382f7103b01c446a47a7938223cc50e881d11411ade22687a7113627f435b8a14927704c4221466393e227844d789ed1e0627a22a1c27923150bee11681751e563cbc0b4851d0a461fdc0798409002a08a428782b10cc6292c15782791a020bec8c08c1904a6092429486510d6623e43a480ab0f4e150c50e4663845a05d40b480f308120b3c8f780ef045208b433147a785ee11344ea4749951a27c2331cf2b1e5e00541b5806d207917363d382d487a73e3c8bc833f06472504226893a82eb148c3fb80f3081208a41168253034e0c6c3318f6f048609040ba82c9084219dc1b58f9082eb03cc129822d045210243fb85230cc63dbc12082430636069c15882d520323cd42e685e114460a1c2f7811501ea003c0e5848f041e143c0ba83231f1e364420f8fe707464a6c0ef87491b6d0c8e7d5917905d6362c0c3841d07a6150c2958a031252114c181832287a7236c49189eb135e0f4c4f44f6f802a3dbc164842102222d24927827904c61e2402688189edf0b5480c85e123023e3c65ec0150c020bac3c48f6e8cc70c6c00a8229059e0b5c07b85a90bbe17844028d010cc6070412185610f91198e1579181030e198a3fbc5250fed206e892903284cf1804133881a8fef03cc3fb82d508422664204904d070632f2826c015045208b40b491ef01de3cac13c8b4904a606fc81ec7bd00520e8c0474cbd85aa0ac481e8b451ade20948c047f793321fdc65e481d8202207265ec0f3056232f481ec0df05b940de2dc81c4a05f09241294cbd881208b481788e28e5317f439442dd93c6283c44a88e30cd201c465e40f388120ca419580f3058e0b7481e824b062a083c2929037209138966ea8c5f03a23892824c69f1e0a0ff43e1c7c318ad40f610785252077283c6fe869f0c2e3c1281bc1c7157a07148e384db2066123c5698753801e006c8be42dd81e60b34163824b06560ca418a8409084210fc3a9822d07060c7410782dca03309e440f880485bb306416e8d7f07fa463a3a9c24b01e60b3418a832906560b1c210843f063a1024116820f0a4a283c1c18752887f2c140e38abd238e136c0c38189087e10723a9d18118320b743a94d019a0240aa772c1691fb60f32079c51d0a46092c1958329062a102400a822d041e03cc77282d31496266480c903702d23f6c797901317063e1415750378f962c141c54ee5862a00543d689992032059c0988f2f1e563b944998e5e9dcb1984772843ea03303dc4ee4ee5a19a47c2079c52504960cac1948315081208a4116820f01e61084169899920322d245828f5521aa26947728733206b139c4d1501988420054114901921aa3e4c680d1791a01406628e835f219a11c43e44ee581a603dc07c816702623cac00791971c511d4e30b8d7e81e70c7418a82cb0b9a17844cc8ee50ea6071c55e81c5238e123c0c4800f087e2b4c07988048ea71d4c07b816702623cac80c841f0cc1406660c82dd20311d4e39982dd14d207643a95033838e2af4689837ca05f) (ReplayFast.packedGroup 6 0x214c3a981490bea30923a9cc79127d05d63a988fd12d2285445a817510d11d4e12883151832090c47482c706560ca40e58815104a03b46898752904b16d4205882491d3326c62c900b15de09ca429ccbb193e33421dfc229045a083c047873307720ddc1c283830746021414c83bf0d9731341ebcc9b184a391c82a803907ae38221dfc525041e35ec01583be8b2f07145fa43bf877e3364626843fa01605245778c06877f313414c8cd920162514522868d0e2a0d1c6e786171ba90d161b5834486ff061c0c788e8868b095410785250a3a148c4438421068a1e1c047873305120a0c06880f5069e3fe41dc83830746305c6268feb063e18e48f48294868b2c5c86a834504a50ade7098149028e31fa0f9c077121e0adc0f9408f877a0ed4399837f0842023c21f82b1034a00541dc838506d60e0c8f7875902d23cac79792811c6a203c1df806d0b2e06ec14a88e3141a225403886cb1415209614a895c887f1ccc1e182890c8e03bc1dfc3b906d61d64797880f08390dfe047825484e7301c60683fd17fd023e2108733002a028c04781a504e6021416383bf06fe0da41a78f2b1e5e38d403683ad862a0cac125843e84e7023c0d280a308421ccc00a83c30c8e0a2407883b91e5e1d6471a91e92155023e3998421075a20bc0518f2f1e5647bc443828301de147429180150842149433b8273014608a412983a3011e3544014881f21550eb61d6888701460a240ad80150452094c412831b11e91cce1dc84210e660b4c4ce831513360dac1d18c01169209441958329048609047c8480f9ffa246433987fe8e670ef44ce8315133600541dc84211cbe2694399851f058605bc4158673065e37dc07681810d6a0d7c4a68875217a10747ae87ff00423c04082838319d2203c1bb8cb507fa326a399c99b133a0ee42108e5f2492269407b8377070a0dac1d1894d10ea38543998f5d10a6139c4868c249cbf0c540b48f2b20d2069424e83c31012041408a91df12320944324824901f209d4007877f03952f265e48c9a9c770c54161882b0ce6197a4cec99b04a924264a58909060a267271ac7bd02cd38ae049890a9c4f004c07d4e15884230043bf4e139a463a240a28cc293370ed44cd4c0198021082579c0cd08390a9612182a484df034413745678efe1082137caf30ace09ba4cdc085041e0e141c188c31316391c43b905520611ade050804c887b10f467445f5979e076c7fb443d843a3c1a14ac5f5087a0a5435b41378a0204dc82e49958ed203b2460ca8f19fa077c5f34875921221d4460899b132a066c6a14cbb99763342584cf2b1e5e2c240b34d519aa2023c83080288b5b123c2d68ba09bfb191c1394dfb9bf60e2a6efc43d18b331645778c9a9bbb0ab446c4bc995de2f226dfc1dd1b7d223e0fb83cc910f0ed4042485b911e216c44382f510c5023e096808e9baf05244984aa99ab23c6c1fd8f0a93eb460c0988aa88f4f091c0e242998f4e0a646ea84a51ba11036206840b13e90c5e18b826e978b09845e282ec936726cc7c44c5f98be05a2499c93305a5362e7958f2f00d90bbe30282ee90f303c4307894090e31ea453e485390a621c442c88791e6e21d26b6ca1d11e6280c6a1c07102a131e64558861127a3b844944c01a1aa30047c945438a8626623dfc1a50f7d14fe29f889c98d7283449f8453143d14fe448852b0a7d316662c8481180d31a61f384668e031c045514c6784f2489a630c1671fb638da62fc0f9019e059a60ac033007a2f7a5f0c3eb0ebe0a1a5ecc097013a00a2554cfe72306123c4194a8d803e049c298880494fb06240c18160942b052430b8f1c938331e40e88e34920b077c0e98c1e8a8b151476447db96161f6a289c1d317c1049e289812712091e4e0e28f4f204902b60568792924f249c07645079c26074462042c38c920b0a204c0d50d7505be323816e84bf24dc12f90551d6d03ae0a18d02810b270404280eb0bb2171c2e985d7097a1024292924724e6452c92b855f0a0e0e2c5ae89d5059d141e18a824b0a0d275670a82af021a26424e0c0eb059202142ec85d708121f161c58f350f9503ae04280eb0a4a163a075c085097a27043e2808504fe12f45048229045a083c292910b0b160ee41d18fd102d2094c11887d501d51f1604284bd0f8a270618a832b049614945d38c750a3a14e23e2c08505aa0dac25e8a09002a108425e8b4921aa157488587c50a36135c55d49ad9bba0fdc6f449859b3e35b40ec8bf89283056c0aa80ae90130044404493388422d2468090d4924f0df429c4901985a38040e88d9891f730540e98c5a91eb055407888e9015d14fe43f853f113d02161dc80849113222442f82f5110523a6047860e91bb074461148ad98c20744713489b896644340dc430391ba23d418188ac909b0a1c40f8466904b1ea4129481d89423eea2b3c567219d1fde31082ae8f7317ec93f47a7853212cc2548efc8e03194455445f58bea375c380429583be0a523bbcbc923562f648c047498e9206e23afc5611fcd15167628e691d7e15146e04749a29e350a35bcf150d6d03ce0798e5e8e03480c6ea46b79dd20fcc77e466391f63afa21ecc670bea077c21e45f59bde377c6e745658396306221ecf231dee0fdc78843d394961ee216ecdbf20aa3af214acc6918aa0fcc62f426b9eda23e20bac0711b21))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62e28e813f096e062c00a84e90f5a161c0c68675100d063609f8379027e005425b851d031613a42c387e9050609943d8820f07060ee407988cb159d04fe1da851d0a4a063425e8229041e04fc5d3858b2216131c116824b0b5a071c1d18bf5070a097a116c253063612f426380150cee31d4121901f0f0e2b3c0bac38517e904fe28e8525031a12f40c5822d041e00543d6813f049647ec33a8f7d0fca17ac0bf817505020fac1dc83850532313419283bf056e2f2214cc3b90746110a0bad1fb04fa3fe42dc87f90b2d04fe00a818d097a062c2bf82530f1214742c3813f089e0dbc5fa413f8452062c107822d031a149428e80150b0e094c14c828102ea12f42bf87890636090479a81c3054a01cc015813e87af46748e2413f8502207c107838507720e8c09f87d511950a961c5841f09320ee44228d1302d2213a14cc015097a15fc3c4827d05320a9412484ff1ff22fd2152c015201e3cd41c583b907460a946268f8f22f20c941df8e4707ae129c60b43bf887e3362192c08f04d50a9613e87f309890a660e086e084db0624860418d854a17a41bb818c84d7326c5778c7303ba301a0c6c0150452062c141828901a20a940c6825302ea17a420f83eb0f9a08b410783b904d620640218bf484d70a6480783a3052a232c36541758a4614740ba8265160106363e688a51efe19d4377883d1ef9062e0c585250b1e0a920c5c18b04960c54291851d0a4a005433a87ad04d606342f3426b8706062c00a851d0a4619d43d6824b062a14940c689b0831714940c5858f0115062e1148525031608b413583b904a60c6c8a5855b0abe3f44136819504861b8445e832502d2049c2a18e88864b452c129855b06360654121828d204d09b6114818b0a4a452c7e8855f248e49cc28e8523045a09ac1dc8253233609b40b48127076a083c2a18eb9104e36fc744426d81ee3cbc7958af704920ed4316426b84a60c6c2ea85d122963f443258243077209ac0b481271abd09ae1468bf4831709ac2f485250452083c1dc818b06f240220c5c3b901ee00542f484e9077e1edc07b850f074640fc226818a84d70e0c20f82530a4a08b411483b904d605a42a1832484d71f3407b8f2f1e56092445280f7051a0054291851d0f5a14941078599091e09ac13781cb225615aa135c28d01ee2cb41368d0104d6432c2268dde8b3303dc29287c91fce070447c88bd089a326a192c377070a0c921dfc3bf219e12dc452413f9d0e3aa46628e3d1d3a04fc75240b78e3202dc07a444d933211344d344c5a1f612f420f85d10b8a15fc83e871f093e0df41d1893b0c11063638f84bd248e0632192cc4b01ee2a320c5c8771186067c4d3898f1312131419240558316015229fc6670b7d1096108842489ff0054438440985921e7a1f2c0630f4d0cd618a8df6864706dc4244311836a28ca115c48707c901560bf805482cf0c447714105897a13fa047c3231261022e1da83bd07720a9412a808b0a0240440b3853f04560ca4047824d11ea0cd47fc82790e320454082882b244e492440780f30e7a30646eb9180866b0ee415282550a7e0ca404588f504a208fc280901102ce08ac163832b011e09341438aff0ed22654204881d0c620b8c0578ce301e632fc34f8753060a283a045c3bd02ce022c04783b9066a3fe465c890c866b0a9429f825504560b1c047884d197225720b3c53f054a095411582c7065609340478f551e6a0cd4316838b156e477c7808f8b0b31022e29f82a504aa08ac194808f04a20ee400a91ef077a4a0405981690eb2059c71a8279101e0cd42f8808b09f90cd67aa902484570ef415282510e6608fc11d8501202208ac07b853f05a60954194824d0772023c4d288530a3e05bc6fb83350cc203cc43a4853a49232fc48489dd195628b2399c22b01ee0a9404783b9077a32e44ee894a845714fc16982a504aa0ca41dc801510a614048088733013e026458d822a90a714fc16982a504aa0ca41958251049a0ee400a8937077a05a47958f2f022a417c42989191dc924de194832b04820a8c1508243015e04ac429891915a5243649b8f050ea61f0c82a814919391a7e34f8f050c2e25a247ad06902ce04b408248538a3e38ec3188fc30d6914fe152808f03ae095412683b90a7e0a24807804300e601744058ff9093a0f0c83489190c8e377229fc08f054a075c12883bd070e253429f8d570476473a152c887076a214c14182290a461474292820f0772023c152824b11ea03cc81d48f587d62d0440f42a5850600541298677054a23a63c38ace854b0a940ba4853876a023c042820f159e20964c588c28e6705a48348809020917d64fa84871fcd14fe65c894c89fb32e412f43bf89fa433a1a2c0a316f905d61328a4b055a1e2439d41418ce6264a047c3b5077e09441a28315011e1ccc00a83b9070a0dac1c183bd0282147c339882b058605bc31885f70d6a137c0dd82070382090446c82b10652102414380df02ea1d4c412853f10ae23bc46a809309ce0be4669453f83322bd44da89bd1a8621fa0bac96711fa22d40cc8af512a105061de8383070a0ee41df8345011e1ccc28791df123205d42fa82b1058e1d4c4748853028214fc0498c9519a6077c5e94141860a05046b6853e90a7214c1038c1891d3287c1829181040e20968028983179d17d66268bf5040e) (ReplayFast.packedGroup 6 0x4f40b885170eca1c4c531802b10ba0e145e8402b82e2118c7e5838d02d200ac87c808d0d3a116c1f88e9a80570d8c107860b14e641c401588c482e313c41c6848b0a4a3ef47e583630c1604f40b8846302d202341f884610d3a108c539907100560d1c388874f08b1118623090f91d3505c6278845b08c602361c68363091600540b48e9f011a1a748948a7302e209aa22dc38d091614947de8363089e112c0b4845b0e171a741e3445b8c1604f42118a7308b61c2c838421b9f960e341b18525089e083c305813d1d5a3a4444080a3198a21742318e9d02d241f4539884f04361a7471e4881891611fc00a8e0d1102122c706847f08c641e47978b710831220604e8097211e16440b5855d1c811d6e598875a90bb01e454f907720cd0e361c68363093a22f23ebc5f920a10e361b1849d1822122c00a86710b5217942c187d70c4a1ad442e81c1071921762d489e51e5e008a3ebc67110b90d8e23183628c6300543eb85a086c720bc051852508c618d42c4858101de03c4292822f227241e424e848b002a094c0fc823b03f600a424f836309bd113e29280a320a63f2c02580a308c613dc260888106f60ddc1b390c7130608bc3189079091600542c290831ec20bfc49b823b089d260e863822f1e5e41e44c9898304a609fc24e4993891608ec12582af05aa2cd22dfc63512823cb42df4983a11e24da43ac227205d05e632381788917028c24547ad802a21d2249c2d7166e0b52245c48b09723f2a245c3870a4a43ec11787ad20a6260c24e8253047a07e47e58b8309da3c3400a8353091603c40778f2f0925260e87d89831f951eb62929053045e1eb424e824b23f6175c40488c91e4217e410647ada1f608bc00a825303f608fc3d684e905fd262e31486250b0a128427648f7802a1eec47b448b8c521894325848a93070d4c13f81690c5218945744955967a31a24a5cbe719fa07446874945831204ac249493782d208bc404820c92672064128474d8e9a0d22487c015161108161058205091a141418d82fe8e171d3c015914c897f243c83b9146888f12fc26289328837106c20b86470c9e111c38545ad9c1635e42d64933897a12dc490c5e9011524467f080f2921b19241e1490981e20132403c189025e201a419c169106623f218ac187034a0c54484876302c124260c381a5062a0f4247ac4331c51221e27d884a90fb0b2c12c48758f7623220fac4f303e921c667086151999215679c8c6290a72b3c10781d6909f3ccc754438da48a094a123c2470719212630c8516908b0de426248438546071a41ecb9f084120ee2848208906720cc6438ce4906734cc66781451d991ca63388b8b0e52232206cc29b01b1195614e8655015d20b617991df106511c62388ce701d920ae0a18cde904f2e2c28e4821889a3062407c9ad1b99201e54982488fe717a484185928fbb2d2487283648b3f07740ed8c5a811302242cf850910590a161f582848fab48e43bf47d187f2300a3e4cae51f591e9e8bc8f2108c91e7e74984971a511da61118bfc8e770ecc31a4733802a1ad47ad46cb811203541718a408d3f035417186ba8ccb3c843e8466184862ad232ac08905c62a6c57c464d9bfa10722f5cf590bd518c6326909a8c5b308c7e78c52826f04dc8c6460d839e3882304c4b120b1180632786451ee116b62d68e0a8947128c6f884ab1be5128e25484a5094637d2212c4f3084917fe78c8f1b0c2a3b322f5c601093d179e1118ca08ba72eac56e8b268b7f195431745ad9bd6073c71845998a761832055c0ab0b32067c44545758b3621f21f7c1990ae9015e02b8b4f07dd1696367829f244d166605588da8b2f0854722458d891a0704872820b0e75148e71985a30432460228ec62f1cb63a9a253c8fd12d20bf44aa410b944e042a0d1c4a7068506860d081a310a90c5e18b883a898b131400a851d0b96177429187bb0bba175c2444523896e04fc1268ad88a3b147429184c5027e09542ec85c70ba612f400a83150e3e248412845438e3e408a291c13f098a147412a85c70ba612f418a8ad88a3b13142a186710a3a3c4c244451d898a150c28e841f070a0ee47ad85fb24fe148a2a1c13f04aa13142a18f13027e0ee41d189190a3a19d42f185a7165e0f9c2b5c0f31331150e09f83b9077a1474262841f070a0954194891921ee09442a1823d048235344a6454394ce148e14a89988a3b131409f84fd859a0952262c4c5098f04fc12a44c5898a14740458623027e131c25e82510656005427e827f05a6150c28c8ac51576090c504828d13a913f6262851d0116188c09f84bd04a20cac00a852305a6150c1d185191576127c11f8a090aba0ef427e45438b621992291c4c50a3a022c315813f098e12f419585810a861f742914543802a3ed2291c3bd0c4618ac1be8cbf0ea624446558c9d108633fa28ec13f2282022a263c3151eca4922262c13f002a0dac128825501160cac263827f0989131e25e82d30b1a146455d823f048624ca262c4bd04f6450431185192172127c21085af0cc910fe1fa8e8e877f1c7c493432588d611b44fd4017802e1eb433241cd86fa073215bc57f0fd10a9617591551041021e1068e37010e28c214cc0ed09be17fa09fc887027d08b65f28d3503be33e20c6c5a500e2216a0c5cd0d03a22fa209fc13f0a4a062c0458ba71f75)) (q (ReplayFast.packedGroup 6 0xca411d88289147270c69b8c8b0292358a42cc8a300e221623b6c25906521db23e0c7c11ef227224eac22309e201e47a0907715ad272610c82db00fa07d24e1c9c3028e050c67549c399aa051476b492b8286270a48bc92b05ee245a4e3cc4918e2185463749c399d6185467649b7820626da4d6cd831d9526760d2816080f701ec1834933955210041fa8f0e89573b4452783ff1e350c0630a84ab060123e603080728c13182452442179a62085c68d478d894a1e32474c231038d1e3630b83fd0f1915e6255857920522a12473c615095613cc8a387611e8e1b7c2a7914882c70ccc0b1478d8af240a43c642a185422af22cbc8e7043e165a473cf451b091da65e58769181521562968238879f19ac1e748418592008a38fc49f0d6a1c7c319479b8eba1e6a212c4af0849202e30a84768457125411541ef83de28923f6c50511cd1f6e87d880a80ab062402a43178cae0c5a3ebc06322dd19661a08854826704cc724460d89721fb218cce6f1e9d099e18c89c2836f06dc13344fb89b61f6a1e4c0150791126e18e8e168457126c11542ef802a0bba15ec2bd15e9132e87d86588923005424844bf9826470a1eac2cd04a50d8e1139010843718346e841f187aa35a468383631a9207c4646822120a907c6683821b070e07c45f9421b9ace086c5f98d0703a620c468b41f183a2076c68b81f11a5d12ee2e4924887ab1f5c5f9821b1ace0f544228d2e87ab1f5c5f981db1a0d0d8e1bc836306f62fca1b1cd670437077c68341f186c6134c82181c700320a6c10d83d51ad2096c0f889331a3d0f5626981c70536086c82180191a7207c425f84cb05b612141068d1e86c707c416c8ab30476090c68f83d51266086a0f8cab303e235a427d836283e3143c0f890430032341c26584bf090a12ec1068d491a3e0854683838717e623e41c744bf89a6071c25f84ec8997134c0e3829b108219444e384ed0996094a420c50f1a0e21041c38bf31566267425d8d4911d21c543638d39043e0e3a0f8c50f070e2fcc118823b1a3e13cc6838031108208540f8499d89a606cc2768605066d266e11d8993827e08ba0f8c1b91f7207c21eac29b22e62b3400d83d50d7524ce16d8d3891f321040ef8d670d8a1c4c1bc88e98ede3522371c6e3066e075a3ebc8e91a0e0e1c6b383410fae35a426281dd1a5d1f5e47c87d71a0d23e682a8d0691d30dec6a44363896e134c1b18f548faf087c69c47638c1e193232ec1e103b6477220dc029001a183c32e841a8aef3a247428e811cc215dc741464982be18d227bc5350fad11fe8098f0d203d0c6e323864f0cae023214ccff9049b010c0398299049a202c3244299853204fc117815902a60a9e87d87628533010c113837b13063cbc80787f112660c6c14c84f7054d0c6e11390690496083214cc253044e08a41bd8983070e0e14807836f1e5e083c00a831b047e0f1c34e88e911f2193c3228fd505321e1c23f48e9a0fa47c44744933844e08a428583c68c93010c3f88f01201e260c324825520d2264c105464984aa0f0c324893293271254242849d248a162a4c1d0fb1fe5258e4b1896892e7117c0b44949818a051c1ff8e6a8bb711e454981608b93176c2e48aec87f73bac77f83fb1a8d24de60d8c2891cf08fc26648dd91ba37e2415c82b1a8d234e0e98880910f247c6b848819102088410f8ca69103386410e8cae90bb217415f82c51391217646b82c111a5212e8b08a4a908708c47c448118c9e191c1be8842862f191c14f83168ecb19d416588108e6b04fc369c5850f5a25ca368cfd523363d8a344c0210022080440c454d828623f222dc6d91fdd086e10d8e031b4607440e9845b185d086e368821b027e39fc2a68c2f0eca1a2466046d1843604fc73f854d185e368c01884af041e1c2438a454d8a9a116e1c38e7c8437153473e821b070e30ba10dc45b0a9a39f458c821b048606cc26986d11cfe1d94660823b1c72368c10a82310e6a1b4c3a883a51ce91cd63b28cc10e261a263e086888da312dc4438fba88b71b4422d8c2e8da3153473e821b047638e46d187351cfe08541c086d08e6b153473e901509a63eec12a873509951d9610d823b1c7208c43b88da28a9b368c6f0821b047638e4118854d10621d94660454d9cfe05c42a68da28ecb368c01b8da30952295c3698713068e0dec739454d83ba399210dc21b0a9a39f46d181df185e017c1078da300e60114368d0551ce5086e4258da30da2330401b854d1cfa12a43b28c2f21ea093c10d86ef1292399442e81711c7239b473f88e700ee1b0242ec765185e017c3f8916a84371b4410d8cc090970a1c3b2900f185d1d962a68e7d03be368a368c54d1cfa368c4188de08d130edc739454d870639ea25fc2cb04a511861648b2c88b7368c0ed8e64871b08bc1284363836604fc12882431095086e10d8da2851b0e0c0eb421b843a39b20b8c37b098901de03b86d10d123e547eb809505fa451a0b5c54d0a9e39da046c0ed0932423c0b5402b814614941c6802b09163acc1b18db308c6077c0b4828d187900ae0518525045e0e34015848b089e3a5424e8da703a6381c11d82528057028c1c6848b0a4a3ef4107860b027a00ac663803910ba3a8425f8e3f08c62ac4388874f0d3a122c758860b027a108c22c402b8a4a08bc1c6848b0a4a3ef410d820f0c16) (ReplayFast.packedGroup 6 0x482c39292250e9e04f422c44b180a611541a4837903be2a0a22ac3b70693014c0bd814914220d245368b631586115435f921488ab3d341d283fda4162d421a4c34914221c740bd814907fa48745db8ad508aa1afc38b8a5d06d62dca22ac681167d0d2638e8a2f142200cc49b817b074a0d245db876117110d260a484b106921c443a7817b08d21d3422a8617168d28be38e805302f605245368b6316b61d2c1d28b509423284451f838516ad284638e814914220ff490e838514a12846524871d02f628bc5db8ad5007e1d845084a2f94b22b441c28a2e94b305ec0a4803f0e9a29641c28bac9493052438e805314fe0ff449b803f14c928461d28b888e9b12c43a64937829212c4029817b150e29fc3a6c74d24191d869058f7b06951c76029817b07760e845438a7509e2482c7a6876100a62994029817b150e05249088a6a8d8f486c390439588d211ac509845d1421014e49b805306ee2aa2029c93702f6014c5b1837906f62efc52c81df15b5014e49b814908da11ac5248abb0d8e0de41bd8b7714aa014c1ac871b0e460e541cf8b8c8d8f2aec236846b169a2d7c1c38a3f00a60d6438e86c7005a2b0c33f8b3295770d9c1b68b5e949324dc5ab837b149a27fe0ef8ad0926f2aec52481490962486401c817b126e2e445bd89ff07fa0e845db49378962486401c89370e1a1c4438b874f222a2da41d0920f16e52aee524803902f62aec1c1838516ee2efc52a89371f0e297255dc1490962486455d922094930524258921906d629240a48abba43a0e845c24a49829212c490c803902f629243888bad170a1d3c90683a1174905ee0a483b5157612c4287846d07460ee40bd921917120ff44fc4abb96ae2aa61c1838515132d7c51f875f83be2b0a205c5610ebe3ff4205843301d927fe52486419f0e44520bdc64108da05cc0bd863b11223ea44ff414995be05245e383bd076a0e8c5448b65172a12d490c414982922b7a49bc4ad068d05260a4893716ca2aa45bf925b14b92aa60a481df06da2f0a52ec46d08d641b249bc93706f22f0a49bc1df029329740a4837b16c9052649b8a89095e05245dd83a124322e520a4c93715122d2c2348619029211643a787110a5d24de49b83b716c924de49b83a5172924de236846909e20e447a6870d0a5d05be143828905922aca05ec58502de02f2046c4bd0fd6189c0464933844e3c5c0b0471f866a1f5226fc3b707150df683c84df0e3d07361be81cd093e1e24286421384261d421f9c933155207c41f98d4e843730a449b821a956f39c40e98e0080f7155c03d40eb994203ac6e04ab598fa31ec0e98c88854343ec150471fa1f61c7a3b6d0fb0ed92ace87d8ef2863743ec18d45c9a1f6172220dd0fb08352a9687d8aa4956343ec64244bba1f612ea046d0fb011923d687d88f4931743ec4c546d1a1f61b42394d0fb0e512a8e87d8bbc877f43ec1df469fa1f61a7a365d0fb0d9511c687d84708cc343ec3304543a1f6150a02bd0fb00ad2a6e87d8cc8816f43ec05b4995a1f62652043d0fb010d103687d840c903b43ec40e49b3a1f626ca43cd0fb10f11d7e87d875e924f43ec4934a93a1f62f824a0d0fb12811c0687d8700951b43ec5744a85a1f635aa0aed0fb02b9183687d860c94df43ec56040d5a1f60352300d0fb0c01299e87d8f608a0743ec2814a4fa1f63d8a522d0fb192128de87d8e28946743ec5514a25a1f631d2511d0fb15fd281e87d8ab6911f43ec51b4815a1f6288a401d0fb15791fb687d881480a343ec028400da1f6003233dd0fb0cf5135687d84d4893343ec24c4705a1f61c1235dd0fb0d75197e87d865e8ac343ec2b0464ba1f6192a250d0fb0941035e87d80d687a343ec1e84337a1f60cda17fd0fb05fd065687d8194822b43ec08a40eda1f603b2057d0fb015d1b8e1218cb68cab43ec53745a5a1f6054c6dc815900190cfe87d81b516d9023e04790d9067e281a2cac3ff144914d687d8bb50ac1133687d880304190f3629a8f3e862f43ec3714137847e04da172c199164907be17287ed21f6177413c83371f0a17f487d827901a20c5c0f78f850b4a11c2172d0fb04f2034418b8a410b2a19544478a3303223c341e682e5099a03b2447c2791482165432a832b0322223c1294655a1f61954786901094830ca416b4a33a1f607dc11f8f848b2b06442ca46af8b02162424f428d88062fc2116c229231905c61168d3502e20de4698422d89c208b40b8837b1a6105c61468be50d5e017c0b88d3719f228cc11082151902030468c4a33a0aa33e2518c4ad22661d42357cd0919f21abc0e98d348d5f0a341c38be4851b33e4037822d00de05c469b83830d5e28c468c82151aee134c14646af87061abc03781d694631abc0378251047635da512c3fd03e128561dd822e8d5f01bc0ed8d771a460e0c269820f051b3ddc1a09097090105c63578be519f20a3469a81dd02e2348a357ccf9051a077c69a428d870e0ed41468cf9010a348c0ed8be4851b0e1c1da84c505191ab61219042829f053c3568dc504423b72356c21d044637d20a7cca519ae33c205cc19b029e1ab435786a50d2a02e408c47478e8e1f32504d2671b5927ee1c38c6c854b005411380a1054927d60d282ce93cb1894314837c833b19bc0ce49dd93ba087c1088d1c93bb341410c8cf48b2f165c72949c38ce6))) (q (q (ReplayFast.packedGroup 6 0x4de3118627049a03b425e852504a208142ae855f14e6188c313824d01da12f42928137218e18ac1de81691e563cbc0be860b027a0814121858120be20243b382b5034a0b4c7be42b585a20ad41da883d0aee213c4c3424d876a18ac1de80150ab2188c0b98169158a05f425e85191bfa108458884c5049a0e2a0bec17d002a188c338832506931fd4076432582fa15f42c1820505ff149412842f3801a1362102c231004a1e220bec67102fa118c83941ed805609520bec17d039700ac4bf417d8bb2175c2e38671002a15f42c1817d039607b43c480ed05fe2d643128fc104aa069404c809f00e61ef40148165022a09043e541ed82fa09420e5c17d04a217642e380150afa160c2c286710f1203b417f862502d23cac37a9129101208142c6824913ea403c62f804b0f3905f62e380150afa160c2c286710146072c3c4824b01da0bfc1678625038205f20e5c0a30b0a072c404822f14ce08320e5c0a320a505f60b48f2f0dea0aba0bdc6230c4e2072000c0010b3105de0008fb0829700047a841498002427a0a2c00102f903e60008684819f000432140cb80021d5a05ecded07fe3412029c7ed0395001621083830179000e76884ab0b2a3562000c00106da000a000c00100060e0c5b74003800200145bb845500050016001836b13fe2ea2001c001000629341b58a4280070dbc000838516dd0006000800500060d22004c27f24c9000e00480cb019e0e94001400581f2033c0208001019600140298b9917522a9c568907104fe077459440f98012000406580cf175205241ff817a801300041798b5f02964452000c2f300020514390867d03d9000606783a501960004001cb850e361c8c2368469000611d41c84001819e0e94236846908d629741ac83570012000423983470e1a3d341c98387148d032e17980cb01f228fc52e814b8e361c8c0a2c0cf077a0e941fe8b6281f3032c17980cf077a0e945b18b5124161c8433e911507122d7a065c1770e361c5c391870d0a5e052c56d920b0a5e2b2c1d280ce800b033c1db800501f2032c54c40f981f2481c398867d000a07b207cc005019605141fa8b5b0776033a065c00516ae03e406587310cfa29741c28a3e81f3037c58380d101f10bce1db80ce83db445422c8b5e81f3033c0298145008e03e413e83b7160d051606783b715310016067800507e205140bdc3bb1749051600283f107f2051406587310cfa05da0a2c14514ba1c5c3868a63019e05ec1dd805317662c4c25c85d5218905ee1c18aac828b0e1406783bb14a10016002870d0e2e0512002c46908d605ec1ee83db000a1bda0bdc7310cfa051652e9115028a05de1c283830691052e1de80ce828b29341c38ba8819f052c067814502f611b425888910126415423689f911c2038c5454173897a189c28c84d5093d052e234846d13fa25cc067c17700a6033c2ae8fe707c20c9406f8145068215b431f846d02e627e4501814b0c720f1c37a89cb0a1e49cc13f877f136a07b4494875913c2238415c82f70c3907b60b9863b03d9052e23683e100a6117c494814b0732265a0bbc053019e15747f383e1064a037c0a2834108da17ec179845d030e2c841e386f5097a189c28c8051002a37f424f82af0a86481432089b4819f037c19283e1072a180c0a2834100a605dc8b68441088624ec1e3864f0c8a19440bf8187019e2a6c20c85d901ea3df40218f8f06bd05de1f083250c06117c258814b87c2117422580df00a615b431f846d02ee05cc31d839b02961ac43c8861f14050e6e23689cb07c2117423682fd14050e5630180530ada18fc0bb81730c7611ac50289d3082a0e5422f839a882b180c23589d300a615b431f817702e618ec8b6893b14260e6e2ab8938873309f4913435f963a2afc0ed8a3a864b11b41cd832506be13e44da846913fa0e6441180df00a623843408587132d0e6e23684f9136a11a44fe83a107320e6c411832501be05141a080530c8210542ae88e10d02169c3f48b7500860e2a340c46d1402014c2b681730c762d82320c0530ada11b40b9863b083e23845b08a0089f311b4029832509f21dfc13f8996888b43541b58f66882b014c2b6846902e618ec20a8743082e193c0c38445142e2d844754617802a28ca2abc2fd16d513e6029827d08da265a1f0c46d08d227f21b3cb9d093245020a2c17b07c205141b3846d08d225cc4fe4367953211b44948143166505161f083b302d205ec1d98367096205140a18b3e896311b4494436789620e7c55092090e4219f452e8367153912c61bd837714990f860bd83e106ce0dbc51f875f15750f861f08b4d06f20dec5bb8a4308ab077c56343e187c2115222cca5d09610f861f0845909630e1c51f445987c2014c56181db03a22c7c5408aea88ab0f8422a8b5f1586074c8078aea88ab2a241f0c39f06f20dec1a4871b0e4648245c68a4703be2b2a1a4d11514ba29520bdc17b14da0ed4543839f06ce0de453a8a7115061b1c90540cb8aae032c1f0417b94f605ec1c28a2882f729ec1c18a8314c61c3438b8a5d06d629c20a4c641155d014e029834908aa05241d98a7e8293014c22a845914c205ec5438349029210043a5839f14e9116622a805308b229dc0bd8a87069205241d984f914fd11661a4805302f61154543814908d229942588a2907660e7c53f8a750c26) (ReplayFast.packedGroup 6 0x54c0ac80470b4a00342dd84f520e20334936836516ba0bcc87282cf0cea178c0be924681e7026420e8015008e07bc2e580f306da2dd2079c1ef023610742eb80470b76057c1db8153108a1eb41778209059a406c00a815f01e60e942fa4209a0e215aa0f7c3b7098a07bc08d8209058e028c4a64209883a057c08d83b7013205640a98015008e0b4c13f80ef0c92028c1d28f05083612941ed41ef813205640a98015008e0b5c5d880ef015e02cc129411b8132011c10783bd076e05640a982a7083a00540af809101be0ac45cd81ef1e1a0644104824706460d8c00d810f015e03fc31082d304fe24444718895033e046c353869500e202ea0f7c46b08f2054c0f782ee84df07bc137441d8a9a1074210454d814610741c285d90bc20ef400a815f008e0e94252864902b2095412891fb154a0904410441d802a011c20e80990c1d10760518153008e10740ac80af01a602cc128441d8146054c0ac80af002a10743d48250883b0dac8b2841c8a872fb40ef8cfe810b021411745358c2a0c2a28dc6731ee912962fa893a86e70ccc252837286c32bc4022433d84461532150c2bf067905ee0bd912680a3189c02842758ce609d2087c10f06c106b60c382a082c706b40b144b58c8a12d2096c187025912c60c484b0845716ac1154475802211d201ac65900690f8633783e0825704dc0954357807e0d5a27bc51b09ed12860c484a080ab011c02a452584fe03dc8a281370bb210848b28b0305a604443398f7521f220f2205c179171618d42058421083a0dc431784c30bd9147600a851c8a3f21d412a4519802a209a280c6730cc9015e2b08056816f16e405b44f9861e2f1223fcbb908fd01de10c8076800314f400043ad86520eb226cc31d0fdd135600a884a896b194447a412d825a2512258c17f0d3d12ae00a85ea881b103432a44a182fe1b2a1f8c4a11ac235141f88d52894347941ff9292893f2acc1434497834a19cc3f142fb8cd60bea249c6731e424234317404b80962ac2244c48d0a0611221c8c083009108861c887690442087462744758042020c40c447384624112236c3bd077618ca235c5050a120cda234cd591e36378c58a8eee811b181c232402d811a2a545ff802d192d0d263388348806b3ce464b803519f511662d487a087db14d41f6443d969e035a108c211000a15ea108c43d1962324c1088cc2813f027c02642bd92a20af44b3445586f613146af444395c21b642da4323802a401c041815302b20c8c0148961047a045221fc2890b7a17a44d242ff93a205ec4f38df082f7087c2f3417593ca2e9a00bc1750ce6005425b813f04a214641dc817b09d21eec00b873282eb147c0ba832f0302005429282510a321e9433982ff0c46005c21f8657040a15742c08f5d107a011221fc67304a2146417f8623002a005c51984210f550bfe00a89b1011505d621f82ff048619cc26984db02ea0ed426285e5011510fe0d9851f0d6a19cc17f824309120146325805082eb188c0ba4339982638146184213849608344c941738302063c7978ab0808b10fc61b837b02e63ab47488045088636b401f8251046208ec71e833904260e945188e9c842705cc022844304a208ec71e82311d5a3a446d684b5007e33148998a5682e7110c21f8c371d2201146d684b5007e0e8c0b983bd04a23a7471e8cc5046244cc10944439b5a10fc61b83870ef901162218dad087e30dc02290010ef90116107843f186e01145674443887e0e1c61b443f887e3aac1bc806f10a510fe270806f1669105623d889a87fb1e7c24b843e87f30e1c0eb435389a606cc306835287eb00fc60a402f807a00ec01743e18cda19a451043dd865619da06ac289050e035414e827687b7258c4ae4311a4660b52171c28707e60374815856907d618e4513827684b7004c7af8818845308a4696813f05c62f8c67b81d70706096a114c2e317c633dc114831106f2096a188ccf718fe088482a8d2485c70e146934229876e34941de8d2d045233da12dc1df1a5508a669181b5843e41520bac62701d905ce3f8825a8283069485a40f981f22c32046c039006600fc5e540698c4a18a40764005845201a4046822904aa05cc128823f047614040da86730706147c38083b9000902360b981750a3e06d41148251047608fc12a838306d60ee40a08601011905d611480698a0201a40b98251047605d20b9c22904aa140422385270ce6075c197817f0fe2082c7f282550bfa12241de8f7d03020b8c2fe8501036a18ac25e855f07460144188882d02e61e94250902b1e6219341288017084220cc8e78d5687372fb47f48c64855f0fa48bd8a85003604248cb82ae82f705ec045419b833622aa134c269050d0e660df8408872b023c13543938bca22942d48b2287232f745e5821f17a50e2667f84031bd10d7e361847b1f050d6630986191d850d5e0189156864b027402642e1808e028c48d42d1810642fa13ac5fd05da08fc076424d9f2e115a0f6c9dd04220fe472b41cb970e2d9a0aec36f082d04ae126858902ba04ac0f6824d0b120574095817d05ad04ae2af827502561bd40d282e082bb072c0ae8f311fba09342c4848502fa157c520829d08de0d8c2318ee482bb04bc2fe8fdd049a1624242817d0396124c1698fbf0ffa0a741b1815c856b006c35d424d82fa157c2c8827b0395)) (q (ReplayFast.packedGroup 6 0xb0c26181b2839b119c001856101da10cc4aa41b3870a3c7c02f87c703660e14233800305860d9487a8fef0476123c4aa8431086607bc0e643658db221f481a89a4851b0d9414681d10b1a315c0e985a48623087c30a83108b4b0e1c78f458d83a607441c2838318b50a361b281d303a206ec2c68f1f070a0a34123458d87060e1c76f436583760e241c2836503b216341c18aab048d16361c4838506ca07641c18dd087130e246e6436586ca2ffa2a1c1cf183d14ce2a18d5a824f049c0b84521907a1062285c4670bc22a3a281c0f704521346142899889733fc43b78bd088ff148487344758bba172c2358a448893234417b88c687c71b8423f43c99af603da1cec0f51e862bcc21043998586005c7fa4367884643e21a9c13f03ad093e041824e868b12bc0dc42b585360ad48b3424f844e251c127883b065603b218bd1130e4e1d12177c29b06520cac40d41ff8c0212f41b3412d862e309208dd07d07d60a0a043c383010e04b408d87f91e9e06561c39026825b021c1258194823707fc012811b06f204b48848765083e0faa0ffc087004a13ac27486751efa05fc08d8379002a1814178812d0f6207fc7c0412d87060cfa043c12d0586021c1178379004a046c2f083bb05dd021e1bc8025025a005423587e9023617841a282c30f5a021a1a2c24b0259021e16682cb06520bbc499808685df000c0b3408782ce119c2328683244e0f8c043412d82ce0de4012811b0bc20b2c16682c30f5a119c0018683025a489c177812f08c904b62f082c30f5a0d141c3812c868b37942f082c3173611ac20d412da12e28f409689c7129d0cfe2338166825b087c1b2812c84df0d5c0dc411b867e0b3407b800d059609bc40483870bc20b0c1a28251023608c41a98bab1bca133a1a9c46b04150d1619f82cd01ee0b2c137800d1012092c4c9846b041a3c5c177433f804a19d49228f7d01ee05fc1c3828301a20e0c27484eb03ae1d9457183c90d750c668d88e8c8237005408d8533092103ee00680fa856f08fc4ca4025804a0e1c25c901308e905160a286db10a906561c183f8804b0e1c01281951e9e11d2154c8f300e22282142c8c301c6242a0cac0250b86027c5c784e91742157c3f4819504a6170c04f85cf0c7a170c2e7809f0706411418c81d71efa05fc84c41958b9e170c04f8b8f004a13a45d0855f0fd2140c1c18b4109721614131827d050a06549228f7d04a205fc1078449011e11941bc8f04832b094c012c1950552027c1c185c309ea1cbc0eb84e904620094050809b0f420e64121860c855306541c3809f0706075c154813f0abe0cfc11742a9813e0e0c0eb813f0b860aa4121867b045d06561188025013e0e0c1a28605032a091412182b706a6092c1fc4353917a0e721a2c3870706027c2e781d708ea090c33d92010c96006c13b835313260d1414044cf980a31bc8dc8bd688eb0e0c6b2839c856f08c4012857f056e0cfc2f8439d813e163212dc82b1d8103361e3850b099a43b4385409f8ca609fc13d80150bae12e480984ed1706133c04f825905aa094c12a80cd031e147c12481f90fee0de4026409f8bae12e42768ba706562a3432982c70bae12e427684d1099e3c345c18191202609fc13d809f098a0b0c1c1898b066a17f459e83e704b60944043820f045e175c0c884b909da133c1c184d1167a0f9c1bc83a504bd096e125841b10662d6412d8475069e0e7412f4311895e2bea096cbff043e317204fc653002a09fc13d85d709720de41c3809f0b4a0eec94b84ed019a04b418845a584fe175c8298f3a8b3327740b843fd87fa08a2017c02f19f5164613d85cc8b1b0e0c0224323896e18d42d2858d0646122c821800f1af51636191858d0b310c8e25b817917160c8c24385910b33166412945a5847628522ccc4b70476165611783bb0c691646269848b04960cd48218f4f1366006c0338329215916361258587858e3d3a191c4b70c6a3c841dd8322893f0b1c24f45599cc606e229fc89513f202a40b3889513c6282c59588e286eb18147ea416782ce25dc125853f12b9059e2c3893113320b3444a88e30aae19d450583130a5a029c2ac8e67141e3df40c080710b1a273c17e8167140a1f947ec841f06ea31222c6c30f0b19156611885911331059e2f981250206059c0a289b90de62a443fc453f8b0e29e44cc889511c6155c5058559141e14fc4fc45598b0a0b342ac4591859a1cd4128458d902e26e22c3d1fb133115ee05390868aef0034713456b8bbe0f722aec29b1035131619481a685870ed42624137826e0b0a2acc01711921eb4452455787de2bf20f6c21f03d915368c0821f1c65039e1ff80e68a133f144534409834a05040068fda812f027404b840889eb003c00c81bf0f41129622c88ca887b22ac46a82fd11e5107628488368837200423c8b9a87b73fe40eb4285a26e0a121e9d2610e2a1a340a18ad7001639aa1dec4af18750d965ef8403181909c646c827086c7107c2f4432384a6266c12a43179ff607740ed8bda85e73f6c00690b4848f27046bf4209887a0fb205cc071017105960d281310eb200340b241ef8656096208dc605062d03ce3128464819b3c341e9400d883a05640a982a701e603341db8099002a011c2dd838b0b4a003416990710c422d743ee40cd883a05640a982a701e6137c04c841d002a) (ReplayFast.packedGroup 6 0x2464597844d04d50c6e0a6808b00a304fc30084bd07fa07fc18d862706a6014210bccdb1906085c47e414d87fa0e14161814d07fb04fc1fe82c307f10ff61f883f5858624821f8c13f07321faa0e0c1c104a50f967e68250879b069c6c480ae802b14dc00a4127801636da00fc5c50ba203dc00f83e509a20f3492b924708ca049c29c86ce87cb007c2ec836b0706107c1f2858307e10f9607b83a108ca13448518126803f17442ec836b0706007c12983f10b26192c12183e487e315f413388bd0a05007e07b85d906ee0e0c20f84870b0613440b88127003e1f9c1f383c487cb17642b6838501490f362e285830afa01a4102825286df0db41b5836f1fda1f2a06ac0d5015d0f2622f882e878b2fbc1fe81dd07e10efe82a81b9229e35ca1dec4811b890df6163824b03890d5e89c837c842b1984503402f87ea0d5c017403b8076085200ac01507990eae00a847486eb00541ba4397802a1aba1c7c01509110d2600a8348871300545ec437d802a0df21bfc0150e8d0d9e00a8db88637005418d4365802a1d8a1aec0150fed0d6e00a837e8683005443c4333802a237a133c01504cd0cc600a8a44864700545d84321802a2e4a18cc0150c090b7e00a8a4a85a300543f44105802a041214bc0150f65093e00a87a88473005435a421d802a188210cc0150c1d00a600a8028842b08542ac845683eb011c1e441af88f214145ac41ab9e520f0a0d4c0250645032e58287d48193129447240a597ea00940528c3f0a863032052ce11063101f646982fe80f318041d18440809f01e4888813d09e21c343878f4d1f2a0e5c54f84230d35000600083831891001e2b49150800331348c080010586313c003800917fa12a40278bd31f4e1b047ca8fa3188a0e7c6c84055858605dc1c6404f8586313c00383b71b21001e1618221018e2f02000cc4d0586313c0048bfd03a612a48c08d930a7614f427184e701122e8c6108219009e08c41218055134a0294000807d035e001c6228331073e3102000c2c3189e14f429d84a91472032c2f7888f18a223242a580010ff6001a052c68f0dfe02ec1908865049621ca03ec5530aa230ac4098c4680ab31340048d9323022ff425481d30586313c29d853d09c6139c0278231011208645e98c21174601541648f3518860ccc03e800789e606ac3aa86bd0d7e1b54003834480fb029403e8c2a814b308413c827b02e2314458a80c918820eac622407d8a9e31442ec84de80ab08c41618c4f011208645e98c2109e628e402a82d5053630ac03e80a50aaa154c06540a5835e0e94622407d8d1e1bfc05d8321111901560d5824b058e21ac3ef8953116e02ec08086930d1e1a9437480a5022e1af401d8708809f0b0c6278bfd011208645e98c2109e62e8c0d58b0504a6310c19482ef065630ac02a83d5058e0714591804f0bde01f435f838f03e901f619987170eaa0d741ad85530352328c4b74055866606ac4d282cb038a200c591804f00aa17bc0b8803b018a06e435f87170cf20d741ad807d03521e144b54089847605dc4088253134a0ca433a82cb1006471c04442198122143c610838d04621dc20bbc23b1022094c163832906560f948e3817683eb0edc620417b959207120b1c5b30e3d052e7ce81d68257130c28e410ba18e04ac31a40fb85862fd2066c21f043a337a058c08f08ca3062010c20d00421c644ef40a5820216740658555052d00fe10c88e680170ddc6de400980163afc00480cd1d160b0c76c8dc1012205ec82a400b86ee3b3a004ccd3074a00241db8ebe8013033474580091b8200f40b8800b007d00f600690068017033474582c31db200241dd80a51b823b14005810a8013392c1dd803d02e2370476a8341019a3a2c1618ec5014a09fc2bb800923020f142a283670f5d00f676a8e4b019a3a2c1618ed91d8a2d0c01e83ff06961c343878f4d1f2a4484889842b08522fdc7a3807d095a13c489f8a9f03ea1d44295861101623cf40a587730ed61cb47cf86f1209608e416f855302c5033676782b1070a3132039c0430fb601ca004c341041e370400486630901002622580430682403c0398d5f08aa006c02e825904fe03ec004832904960334117424d8fda0302085cc4d23020b0c76c82ff17ee031e11d8811049d00fe1db8ebf0776296c76a400b80160f2c6af400b844e0b4409e80411daa0ffc47c804121be1c54350870d1e9a00fc2568385001639ac57380c5018e108c7348ec922f609ec08540a59db23b541a08edb0cc6184c6e0803f049a392c1e59181070a3b3a005c00b00ea3e94052424d849a0d2a188c27f0aed0a3e5cb8508835b19fc18886c308f61e6a0bbc1ad011202ba067c0a7019e05dc36e828f0f150d4e12183be85af0b0c0eb42af85860d4a0f0c1e11b3e0e0c6cd4005858600120f0c2c31b2a07845fc83851b350a8e25983bc80230084008881903f209520e6c3bb0c7107261c28be6836726b40b8400383660a341c48d1106ca077c78f81c9000607347a7823b109907366b7800388ce000c16b84310546289c0e682430d5a0abc21a87ed0652094a218c2d708ce3d3c9008243003607348b28a6e83933cd41c4836503be3c7c0e48d6f05af177419582d6839313743eb81c900d61f1c79a8467000603b425a8d6f06520b5c1b68f1286cb3b7c62b41b386de0a341c28d11070e)))) (q (q (q (ReplayFast.packedGroup 6 0x6941168463000a125c10b849d0ce6162413f810b20f24a040b491ef047209440d780991f8200a205ac0b5071213fa092c14107761ff2079cfd5004a1eda00ec59b0576139c2e04017802e095400b894d05960ac44d18877003a269c09292451186242c1d18ab9060a03ca092c825059503ce28886910d2e1b5c3b9822503ba150200ec2cb003e209200bc2cb0e6e007400b8996803b21dc0cf88c2802f03cc1dc89a310ee2624054852b05960ac400e89a5248a007c48589a70cb6049433385f3002e26042d481490d1e1dac8538e2e81e70b2c15889a310ee092c4b6801d134a491443b89a3059625b400e89a50562054432786450bfa181c1ba83190bca1144079838504d505464b6887713460b2c00e89a5003e19d404388bf0dde132492392570a71007629583cf02a21dac0ea801c8597230c165887700e20f944cb42cb934621dc1ed894d05f6230c12582ca85f721dc4d1898f0cde230c038878f132d0b2e4b680a7102e42244c0869705961dcc17d89a487cb21dc0cf89a30a563b8471789a50d2e007c3b984e5134d0bfe1c382fe87b705f40b6887700e2230a1dcc24b12d90ab60c787d70559033e2cc859707fe18da010c02104960b5200bc52d014e0c4c00b80ce86c30e141b08a0907710d860be8385000a0f6c1b0837b03ba3c7c7788481043e10fa1edc385077317a414489a483ff0b1459c414584aa06940a283a103fe17e41d291e6876311ac78643a39c5621da1cfc1fb0be10e6605486990ac50e3e27380fc870307fc339855b06ad0dfe047846508d10dce6cc8dcb1f66049a1a5c2390a1a3b9a1a1c4ad1f320d2a139c76f04e60d0a1b7c019037e08321afc35f1c650d8e0e8888086bf1854123cd7f120a091a1a9c2870db212c21a4ca23093d0cce14f8470855f1aec163865e842b085412442a18002077c00442978c9648aa149c0cd192d07361d281cc852309f42308566850b094c12a82678476186a0e4c255036b24bc12941b182da05f61c2804480a3184c028417986f605b60b68c3302f20ed461e417997f6143c0b68c331a7e05e45e8803700020ecc1cf8c39223630d20bcc16d076e30ca028c40100a105b60b68005187905b65fd81b5000102260ef8e2080470d44395401f80460a4c011816d05860abc873801f02f2457431a8671059a0dac28c82c30b6e0eec12a8089045d05b60118293003e0b0c39d4023803e001418d8179084e0ddc00f80050c6a0e8400f822d003e00140bc831b084e232414b87b90046059c0b680f7039105b60118167003e001446482970f720c6c452816d02fa0a4407b417d8a16077c67e416d803e001418d80230dde1ca40b388c9052e1ee40bc8427114a182c0b680f710b223b428581b302860dac0f8817d07f6348469d8d3d044606c42a784f106e505f61fb8d4b1aaa13c4111835482db007c1164023800a007c0bc831b084e23244528253059e17dc1b5837702da099a00fc0250046007c1a4835300461614142834907e20ccc1d8817d0ce216dc31982a1052e1ee429987cb1fc6211c0448071076e264c82388b086a73f540ff43498692008c2ec849906660ec420f87b906ee0f121a4c651003e008c0ff401f803e001414280230afa160c3388633052e0dbc1ab84df04aa0cfe0c98252803f05f42c2801e850b0e142c283fd004644e41bd817d0b0a009414280f7111e0a862c283fd00460ec414b87b91376294c9378d41043e3c1482a8cee850b16141fe80230afa160c83c87f280471614461858502fa242c2c288770b0a268c14285830afa16141d880e3040a14a401182a1131d008e4b690a9102e42244c0868f05963e7c197878b030206ec011428588ba1894338858502fa03dc07685a709320ec48f189a1050a42744cf43338b0a05f407b409d813a242218dc0050f590b5e00285be855f001447b4293800a1b4a0b6c2c302d904de09b913885230014324422d800a490210bc00521f907fe0028fbe83c307846d0410b800a042a0a2c0050a3504d61cc840a8223083c2e94105828e24aa07dc30d09f1022e242838e80a312bc7d3835f2071005e189829105260512002c0050732005c09f8104800b0e6409f8017000a04440c782c3088e08b429383e503ad001609f800505860f6c00b8399027e0144161808b24c64504144408b827e0b0c0eb801701161044032408b873204fc00b800500a20b0c7ec841722820abc9128288800b04fc128839912320144002825523f644b40454005802e01441cc800523be0b0c07d8b9d066604d40ff8255034a4a040b48fff03ad07fe48c80ef01e23ff45858818826b0e6400b8105883e07fc04540fb897a005c16184b706c6022a03cc21702e1005e0288399002e04fc48c4017898e0e6400b83e700f210848fd816708ca03ec09f81ff076a201207dc2c3027e0e6403c81ff0842172445284c723f60dfc2dc8385073217242638675149e03ea03cc105073204fc263801707ce477c03c82d707023eec19f8f0123f6434a082c3f500f30e6400b84c7004a12f42c591fb08ca023c09f91df247a0abc7f782c30b59005e161813f04aa005c09f83b9074601e448c8447063501e648c82c3097601e404588a5165d01e68ef8919020a04d489b80788637475c597414d8dde0952028c3fd058604fc0a6805107060e141dc83a30636107c3e688a50692) (ReplayFast.packedGroup 6 0x1c445c402792ca238c4af8959254a219a011c17100f627b40b880231116278405480e1004e06144ab88db00e2422439586930d1e1a441a886a51f3e1aac29f84530172038c41f89e9138a1e047ec8743036a20e40c3902b0f310386013888b083e236c29f89e900e2422482b80b880f7007c4f8402382e2222c46d807100461cdc0d882cf1116067c4f689e11c5e1cac34983510d4a1e0482089e88047222c46d819f00e227b40b8802313c238bc395869306a21a9408c80ff02063f644f4402382e206144ab892311b6222c038853f033e27b406f807b0c623f6401189e080f7037c4f4810d0dda236c0c2895702e2248c00f888b033e01c40708189208206c4351825905921ce43a08001135e060c859807b020d06260c2895702e2248c00283d702120a14420410d830a255c0b88923003e27c444588db033e01c435486fd20820f5c084830d138a043429f418393e2037c086d231079227aa084c109021a0e242d0417193de27b444588db1dc227820a8c1a92025053e8f0814a828b095492e8252826f1dc47284125800606ba061c4eb05a2081482840b98206038c08c4093841e0954041c0c3010604dc50d889d02ce024c09288ef08a60c1407180b8826f030c1c28125060a144409b4125824a020c061820f04a20e140a28017029e031c25f8bf505f2021c4ec414f859a23c20a2c14f0126083c0248005018e08845d58cad040200940438493143d049604180c3000a083c1c2814f00e204940a2414f913e007c450414580e2000417c89d9003e276a09bc005018e4242041c5b701061082080c9351152217c50592a51259030e03f88ab00fe218449e8083127201c4952893f018608940d840c38cea01fc06382b105721ae4489408380fe107c3a9841f07de020c42b809311e223bc42b839911c1020e20f83850186038c04182f9000a083c0809005024a2762080c20f04a2031c00b923f060a0be400281ff026e040417286a30d521b9c3c1895b04ae00744eb8a1d04ea1e5479085af072d04de002820f10fe26ac038812580920882061c3ef018e282c50688950cd601c4273801701fa48fc4dc4083883e0e140718083000240140618229041e020410840c380fe0014107817101021c642928e4d029e124c2b782a88107107c06382b1162e07fc7a9407f80fe00141078bab057601fc0028bab002e47ec0d28125041e020c8a180c3019e176a061c017010615b41c280c704fe0292041c07f000a2eac1078251047e020c00b91fb084206941c2807f041e005c061836b018e03c44878941000a2eac128823f058e0cac8fd8125081e0d04076820108be3f247e384ed0221030e00b838523f60694063820f078606bc0738645084204540788b17021e0944063877b03222fd2041c0cf022501fe00b8385041e012404083b7027a00148fd8083004a3c340c88287035e1f2423c82c70b2e166413b9109018601fc7354083870a0014063852323f6493410780490102049411e823f0106082c8a18112824b083c12a820f028a001406381a5093a09442318125042e04dc00685f9100e26a2092c46301d30ddc1e340d9847e0a5a066c005019a03641118dd281cf0a0c00b40cf80921ff2063c0c7019e00145d540d985263332067c20f1ed5031e0a882c3018e0edc2cb820f024a0c442cc825506520944120832b0486192c06c802510620eec31b80cf1746454c3b787150d42039c038889481cf039c0748147018a1f8206cc27b01b10546107818500920f040928831004a001451a865d1745052e1408016824b083c12a8251010201241218241022706bc195832901cb0d2400b40c1850e005a040c081002d026615381d681032cec006924501de09440a9800d034a011c0598073015e075c21080990431012602480131676011c0d2800d248a06ac0af842104a203447a586e50166020c10c846e802704940098049070607341dd8199070a0e52009c04903320e0c0e683bb04a2001400983b706520cac04084c3011e039420f80c10c6e020c10182bb047e0ba430b8e4305a503961f48421100a059a040c04903320e0c0e683bb01ca0e1404040c182a222d2040c5d9011e45145d3830f0ac901fe67e81b3043e0fec00b894b02ee07b2024c01700fe04bc04090bf03ae04e40248d8902fe061c2658287013e03040cc80b0818301fc097804901ca0302024c07f031204bc0728081009242fc0cc81130ca2094412481490f39044e03f808102fe044c1288189025e039485f81d7042a14dc32b8187099601240a580250595052e4c885310831044e03f812f010242fc19581d680ff01fc0eb8113034a0a9a089c14b00ff044c0ea8199049a01fc13d858e80ff044c15d807f0472060c0c784cb00920664165d179000a1e9c047863706fd093623e823d05d5044e11c8113214a15c417541138472066408983290292027c7ce801307b2489c175824d0161044e00b8b81058e08e4072801304a20ca40578113059645e4178864f0ca2092479a8b3c859708e400980e5002e0b1c19480af02260cac1288287033200141c882b70826119c3e78465011e17fc50742bb847a094211cc3bb081107560ea8225859a005a0eac6750786052a0d7c289002d06662fe867308d9054647e819912ca21a400b82c712d2199c4b3895100e20e3a0a4c30f002d05068fd80168217)) (q (ReplayFast.packedGroup 6 0x33343b88e4480fb00ec03e80f9870e03e203ec027070a001400b803b00f201f41448259063a0e1c3e480cd1f361b0c37c8efd131a14d40a9407d89c2387203cc03b004e005c00287f1004a01e48e6821b131a32a40a9807d04b22b8413d8fa7063a1b0c37c830b060e182c16c8ab7004a32a48e68907181e450c109820a80f30e14012803b1de2031c01d8017004e01bc0ee81b104b22b84194845b02ee264c4b284e700be031c0ba8d5d11fe01e201dc005004e00ec0128041018e41520a7c3350ffd010603e905480770e140028027024a1204063888103a60bfa013c027041e41540a7806f0362009c020802510620eec1db8227058603e470f8153181e186400b82c302a6454c13f803b1a15047e2c982cd0b1503e61bd91cc8083005c0a7806f0362096401380a304961cbc02d8329044e2a8c03781b10db209641668385003201043b681230e5e018402e82870776029e189881f082e0fcc4718a0b0aae26dc08f80f90d46029c7cf86e7112e21ec2ba8e98804f053c03781b10fe20b0c1c2804104aa09440398f9d06520124780872f0eda20c405980610262055c00b82cd02160554089849f047e1d9c11582e31736009a0aac255059a01241618025076e05548a1841a82ab41544b491cd1c3e18640a9cfb71df5053e1c381cf03ba0e144188e2c802b0ac401182530a3e0b0415f82b30cae005427a88ce82733d2442440cb858e032a09ac01f0841046e12580188197032c91f4107858e005a074c93d10c2205c489408f90c6245440b8942809b0134190408b8336215a00cc2530032022c4bd4019810e005c1ea8018811725e445d886f1dc225d2015c2f3130640b200cc01704a2094c00c87ab166a41143f8883121ea123418782128033005c1298251000a0e145fa8019035e039c00e82e1045e03a4891830f20d240da00cc385189a2fd4129801712ee006433a801f23f6107c2e28f7d02fe0604015801d08ca052c1f5808b124e181c4be897105fa240a015c57f083e0e145fa826b011e1f9c1bb80f7165a0a441f583c480330e145fa8b0504a6094400284210032123c26b8175174e492c015816301ef07140bd85b9029500661298421070a2fd4582801712ee094400281c71f120c3c3bf8f93003209f41e4890301e6450c10983bb04d6114c4be40f388ba1e8a04ecd031a2a07445f84099813a03cc0a98159044e0262079c011000a027478683f9032a08ec4fb833f1e2e06943f6409d802e03bc0788005013a08bc0af815302b2495204ec255121a075c128900f103100460438253013a09040088255027200140d38115029d03264e68916813b021c1c180f3004a2b8c07b83870022007c04e80c881ef094c12a826d028903261eb816d031a12fa04ec011010e094c12a813909d213ac2d482ad07c60e7c168826501ed004600b808704a609541c180f30d660db4012813902aa2b8c073813506f200143e48011030a007c1c385b7013a093c08d836708b2147c6c588d9005a0e842a480c902da041c7578f691f5d032601180c908922c3a0aac08704a609540028266827300940d741358e861e0488441299cf23b3478d8f19007e396208ec2df06b900460088252821b04343098619077a0d62086c2dd0c2a37bc2408ef880b32fb41cd83b31fc500761dd801c809f25dc5068feb0d9a26e200ec01d021a264a00ec01d00b2024c1c28255023a119400f84210ce60cbc0c088b5025221a4459804e8253005c00f8b1705222de409a411d8126007402c810d07060e1422e9179094e3132086c01d00b20e0c1c2801701c22fd490f810d08ca47a400f842121aa40da086c383003a0e14070825317ea005c086830f0272181c591832d100504361c1801d070a2fd407080590e3216e48b4820c820708cc11b8235014e14b444940958496084c7ab848d1f122c5a00ec05901fe0cac00b82cd058e1c6413f82c30562024c06f80951e4218bc2fc821312ca21a445a8071023a1aa44a889670f06007204ac01700b203fc2dc8719098a09fc161838301260e142328c67020601541c6820d143213bc02580948207092c43488b500e2129c00040ff8b72131400b827905860954129833f045e173411e823f003e107c164881508ca10ec382405987060e14225801701be03bc078815508c6117c002805904aa094c01180b3128203fc08182b104fe09e419f87990b9a14fc20f82c90252046419d8a1c82070164129825507060e140864059802e47ec210805908be47a4078815b1efa191c0aa8383070a2fd41d084450a42200c11d835a80b3005c8fd800508c60e0c049838501be09fc1638059049621a44b488b50232067c0dd82bc80b3005c13f8421000a0e0c049838500aa016427783b3012b046401680051c661cf481c88c5231d016622f84630ad6056c1c1801700aa0824002838d0d3a0ecc00b827f080a0014078813d01260e148a9802d09860dac1b2807500b21cf404a86870d161c5c36281b91b8e374487f8bfe80b3001482a8347085e1c3408180591931062630a8308830741546068bcb1816300c30a83f70af105c603888b4829f2df40c9411986be4602086c0e10146264a083c0051d6a3a5c6658ea3007212e2081cd7d1aea00e4647404f80e205b201cc7150d1a00e402740e388723622070c23b17e902e60a781ae8153167c723407b90da) (ReplayFast.packedGroup 6 0x1d7492c40378b6e083c0138379230238cc39e80371f4e1b047ca80af0bb21f2a009c20f002e41540018027045e05dc0098a9502a602244808345013e064435f86c3050e1b7c37c807505aa0a2c5a4825d1fce06a203ac17702a605140138089013e389430a81910762083c18e82c702b60c2409e82d90041004e00b822f02ee083c001802706f20d3c1a6873d0026092c0fc81fb023a0b52009c02702ee0de47198fa70d823e5436186f90d8a1a2c8c08253063a0ca419580750232004c071c13d061501d61bc80748027009c1bc8e33095e460400182870232012c1848517031e0b6427784cc801f009c0968013001e05b203ac27f0982027456b814300ea0c1c18582d90c1627cc51240af804e38cc1238119082a3d02028c003004e14bc616862d05b6308a022c58108fe0d2a001c017008a0edc001404d831a062a022c00306f2009c028825104aa0c7402282c304f209ec194832b1e4e0a8c06e80cd03721b0c37c80af02ee090c12080e505b240b418383090f4e0132057c2a3004e3c9c06e80e2808b0014128823106f2009c5fa812d040e0112028c00306f2009c1078051063a092c00280af04f209ec02a8f270546038e0dc80cd013a046439e86c30286361a057c02700060de459a8377000501f633a839280a3083c013807d04f23c9c13d800306f20b0c15181b90d861d74117833f019a091c04e8e330e7a1de402889d51832094c11f81f7004e000c07182d5053e02bc22783dd066603b421984371159038e0018027059244241d388ac815f09ec013800306f20b0c08c824704a608f41518279098a02bc16a8265053a03541e680e3086a22b2057c5b70ae605ba03ec25300060de40138bf5076a064a03dc3e1064d013645181050c2a07c2022c013001e05e2009c02703ba076c613877118ed003e013812d03be3acc3b88e3e8007005c0018025001e009c02282c304f201ec10780c7030a13f41638329065605640c8823d047e128415b849f015e1a24009804c80f7000c012804504f20654092800f0332066c09b817720262b3416c8481004e0b0c3e4826f0d7e3d1c362823105aa092c7908013019e01f447e807b04b621c40aa86151e1207c20d4c02718aa074470d413780060094013804504f2065409284811c4a051416187c904de1b047ca86c30eba04da0cdc0270006009402282c30f9209e413786c30eba0654092800f0b6e177427484810336090c19b83190569066e01381451c4a202c0a94199804e000c012804505861f2413c826f0d823e54361875d032a049414d8481028a389409bc30102a501160078027032a075c0018025051201140088099032209c40fb8136808b003c013819503ae092c0018025051209840088099008a054481340458046009c0c581db008906561c180028317000424d816c8007000c06ec005018e009c2a640038006005a066c02705410276013809c800703e41619153001e08c4013827b04f209bc35f8f4701ba095418e832906560b1c06681770482090c0728013006a1204460840d000500d601380a903be00d20bfcfa10715037607c802704f205fc007824b04f60b5406e8189918214fa06ec0dd1bfe24bc884417f804e03e4161915304f209bc3608f950d8a1c4c13d829b1c66022412381191fe22a7c2408403156a0e940c54163824201a41d084f709a9057e0fb81b682b3009c0e581d1174502260ac81d10111056601388fa801f003c00b409d813a077c289400f82b2003a0adc0271c4a051429a8152801f003c13d827904a2083c12982ef004e049424087c282a7009c0a94159801e0b0c13d827904a2083c129831d058e0bbc1c180cc82a731740e88e22828b009c28340cd804e1f2413786c30df21d7401791811c660464123830905b244244608481035a11dc8c39016801f005c007825104a6069406681450512056404c815282b30e0c0a9c20f01f10516013856d0abe0294401812f02f50336007802704a203340958099166904ae12981a5248a094400e842124aa04c406540bf8fda00a2007c017025609f40fa814504a60944002812b04fa1f2418e820f004e2a540dc86c30df2003c7a780870322236416c8027183a02940c48338801f05140958027017e0714007891a828b094c095827d061e0514023891a828b094c1288145010e3c3438c8212828b094410780050f92009c54a81b90d8a1c4c2978078826f07d44c9412b835e493401280f9a0aa01e2066c1af041e00940138079000a454c792826e80fb2f5403e8c5c81532f5462e8a57184501f67eb8c2280f3009c05440418212210201dc1931abd00d677d813719b9009e1bd8035201e0014013803b070e010201dc035201e03e403c8035201e001401d838702a501e601a900f004e0e1c654403b804e033401a8043201e005c7808fa70d861be401d8253063a0e1c10d827f225e18547c6830a807700ec01a8f8b00b6403c1c2806f047e01e40118259028a06c410d80110132217417a828e80f3009c066803b047e005c01a8f8b00c2403c002824b070e086c0f7827f025644bc03bc61512d100ee1c280271326094411887711c9d00d600b80051e02009c01a803b00f20a2414387c904b207bc36c8329063a01f406386e302ee01547cd8a23055e264c11886c30d8202b416c86f911fa096c0aa83090c2a21c403b8e5482ab))) (q (q (ReplayFast.packedGroup 6 0xccc15480ed086600c2009c0272302094c12a8013003e02c44978f8e8027005c01382550086089c0059181002601442c885948027095411382d504c2004a021c2d504a6002c2628017004e460412a822f03ee08f402885910c6a03fc72e804501a9009e142800b04a609540c98241098a009c2ec801f1546010a013c003056206ec01180ab09b21c0c36481e5004e078a022c2870c6a11746c44043883e094c262856b0482090c1bb86550311009e0138071200a139c44e402791de139c478400b8006005c013825100163c04022804304fe3e2c03980b300ba3fe416b8de71b7a200403b8de8808b000c00b802704aa002c780806f059a0ca4158837b008a012c04882a70262042c02b8dff24de282c50785111bcd015e001896510d202ec34986c9007e07a2025c02704aa0114067800b002e0c541bd8f0106560ca412884ff133a04c40258bab047e176c20e8a2301ca1234076926b02ba110a025c003133a04c400b91531bfe37346de8cff193a49bc1e94045802e009c00582550fe20b3485f88010006259447e80eb007f139c4b3400b802e009c12a82c70f8a0954163800b0102044401f87cb04aa09fc13c8177045a0ecc4ae816512c604a201fc25500160ca43e582510482012a005c255058e1f141db8255059a0b1c00580cf027a0cac194825109fe05a44ce811101b604c40228a23022600fc935806909f61f2a022c0031e4e0944118823f048638cc39e85a3074e3d240f9403f8656288c08984c1023d002e001800b076e00ae001811112ca23f407584e7116e21ac0388bdf02862f2a013c017004e00fc022832b06f600ac23f805704fe3e2c030851880af00ac00b80450216005c013803f008a092c194837b005611fc78087f100b21cbc15380610a020eec1c0402b802e009c022824b06523c043f8832b00ae0c5430d8227005608344f99065091a1254076844300b63e2c1e8806102620fb420b405b802e1fc410689f315c226748a1835280af005c013803f008a092c7808057044e434c02cc003002e1b64570801900de00d402c80e901d6247c0de89bd09ce26fa02cc85711de022c37588cc80af005c013803f008a092c194832b041e08bc39782a700ba016c03083bb074a2a8c00b86d915c20dec0918f010fe2006403782b100b209ec65f805f244e0bb4327865100ca015c12f405f8006454c09d842300be01d4516800303461c3c7ca8de702723c1203ac0031b32361418b8dc880bf000c6cf8d8f062e376a02cc0a7050d011612c8026807f017c1be8258804f005c0228003002e009c13f827900b238cc8c085a3130a00fc1234059804e005c117800d00b216e41be405984a60904013822f008e00340d38ab0804f005c013804582ee1f2a018c00317be1de460140278006083c00b822f004e09ec0189153005e00d4022824b058e1e4c8c78e330b4626141a384f30e1a23147a387d913920ebc5d74045802e009c13d8031006a08bc04882b10046094c0518045003e249402c818d10b61d6c48e4059854a12ac0e18cbc808b08bc05080a30136094c13d82d500260144090816320f20d740e083a500890146001818d063e3022009c0a101360c8c16a82a5002603ea01ac0031b79009e0138017006200bc143820f02fe000c8c7919f02323f4c2d14031876e08ba013c00318090016471842d1415000e0028002802746a4129400f90b61dd406440038006009c009825104aa08c4018814b01ce02042b68025014a08ec0074031802609540018027006202041db8017050e027c8a980dd019a09bc82a86bf0d8a02247a3871307960e94434817100a100c60098255063a09441188003004e00c454a8017059a00d404f8f0d050e1f2402c80c702ee41540dc86bf1e8e2d540544059804e2a5402c8363044101663e4802720aa06e40a9814501ae389436186150df20c2c184813d05b23bb201ac027152a454c06e81b920aa1afc0448f4702ee00d2018c01304a208c4013837901ba005c018827f00b205dc43488b500e20ddc267405984aa0de406680dd06520c741288231004e38cc39e81190ee23e9c2d186c305761be4071804a8063004c12a832b06f203741288017059a0d3406683290006009c14380310486090451280f310d2257451b88b506ee01c402c403186f2004c128823104aa009c719873d013a1dc419e85a302160362009c003041e004c01880e7004a41541db80788063004c05080a3044e083c001802700620edc00b82c920aa01d404f85e1050e035c2dc879c80eb0b341ea82c90006009c04482411e6a0e2c2ec81a715620a1a018c2b100260284051809b044e083c0018075002e415405784e1013e0a1c3e480d70376054407c824b00460f8416a8fab051606fc41a82a5005200c40c680d30e9103e62c3825281af000c01388dd02a624040a2803f1c4902be107905500ea004c05080a30136089c0668089015e092c12082d5051606fc01481a722a641540018027022a035c01783bf03be39c477d8e51084a3ba2057c075041e005c82a808900260284051802704a62c14408832906560b1c1c581c710520e740018ba7050d01d61db8013841e000c00980e7004a03e4001801301ce0094013803786ee2cd2009c20f004e005c82a80130b6e0f54117819303f600dc54a814502a602241a284af013e0b443618e250a92) (ReplayFast.packedGroup 6 0x2e9c81082aa802f00545fa80170026005400d813f01ce03442dc81f50e320324022822f0152052404a84208037004c00a801b093a49140138361034a403405191430ffa084a013c01b002606948068015248a127408d81af02962fd42af80270292450c0518212804f022c09780cc8037005400d8013070a1eac08d80270292024200dc01517ea004c08d8015027e06ec92f803b006e0e2c00d8149008219d400f87f902ce1e047be83eb189a0f140cb83bb045e07ac08186db0d2e10f42bd88a110c20bf444240418026046c01d803724be0e2c00d8149002a04fc21080cb189a03cc5d3914310860dbc11783bb04d631ac21e82c500d2023c7f5401ba4be00540098081008a23a400d8067091e010433a801f02ce3f6424c8a6f01aa02341e2404189b6123c241858b02ea20f4339814e806f005401b403b802a06ba013c7f108e620c42468212802f046c0094015827e0022009c13f0012004c00b83850bd205f400f80230f2e005414c8f01044e00fc02f803b0172010424d4017802604fc00f800900461e5c5fa80c3189a033c00b80a3008e013405680f4802f04fc0048013002e1e5c5fa80cf076e06bc03184990186008c00f8285029631345fa804d034e02b417386b7013602fa00bc13f00121e5c5fa80cf189a008c009801f09be3cd4035809701120132009c13f0026005a00ac015002d006600c8027002d036e11880f9002d01f6118807c81b300640af801681af005c118812a8187038400c404f81860062001c2310006013a01dc03b0031032e00b823101950106020801681ab08c407b40218042005a05ac017016a0062069c291002d033e0c98018819b08c40bd40c996f2005a04bc097002d03161348016817b0d9c00b40bb84623c5a05bc003110d02ce11883d5002d02c66338016815f000c40740ad8266005a055c231016d02a61188dfa814f08c463040a1968a005a04ec0ad002d024611890f4811f000c515408b8462200a044c851002d020611891c680ff098c00b4079847e006203bc0ef002d01d613c801680e70b2400b406f8006369a034c0031b6101960018dae80c7090c00c406183f2006202fc23b0031017611e801880b703c400b40598006369202bc00303d101560018bfe80a7000c6d54051800636ca025c00303c9011611881c48087000c6da403f83ee006201ec0031b5100e60018dba806309f400b402f8006365a016c0031b8900ae0018dc2803b000c09340138012004c5a9817c802b3c041c2825313263ffc418872f048a0052009c00904a603845fa8285189a008c009828f0f0e0afc16082f50606470446b40138006264c118820f1b0236cc0098e47179a28c41d28da880270edc4c9400b8006004a004c0090776002a009c28d14d1002e016800b070a004c0158009003a005c1668a7d0842043c70787be805b002c1c280130056002400e8017058e0b34194802d02ae00c40ba8052805b005c0058385002605dc0158009003a01fc194902d14fa058406d8055045e04c4121811324d6000c4348377116a25740388bdf0fa22ffa004c00300160e14009802b00fe04f400b8329063a002471991810fb20c2c37d8713005a0edc0069153231e00bc1a3402d800605a439e80f11fe2243c1b4918e8013002c1c28013005601fc00b82cd005a0edc0069153006209ec004803f001a20ba018c057050d00b60b4827f008500ae001800b070a004c016801d0126005c16682c706ee0eec210802b075a38cc39e918f1fe20e8401c8bae805700ac4348171000100b60018017005a09fc13d800b070a0ddc8a980090062460460c918f130a25245ef81d919e500c6001801700160e14009802d04f609fc1bb91530062024c1b5803d058e0cac1948045105244e41258241081a2fbc4ae40318006370c6f68dd31a0a078405e8030808b005c1bb827f04f6024c166838500120114025803f807e2592025c003002e09fc13d837700120b1c0bb8385005e024c166832b0652092c1be91c700c610341d28bef1e920d0c28a84e70096186480280008097000c6258c071b3a36343e08dd8808b000c5ff81271b9e1864154403d802e09fc005838500260b1c166832b0096014411789c30b1216041ab402d8006002c1c28045002e128c049805904f200b402383a5007a3d0c14a837304e61c3c7ca805b021a3d2428b405b8006302c6f88df51b8637b40b5878c805b000c00b800b070a00b40218e331832091c8c783a91309010e001863501260e140bb822f10d225a445a80710086302a02cc00300160e140098635002e0a1c017805100ae38cc3ec8c19048e101c8c7405786560ca42ae824b0482090c02480e480a3005c005838500260b1c166804b0496006402a87d90eee023c457404b800623f4015901c808b0ddc005403380661f4c309847b06a9002600180091ba1010e0018c0d0c26301a018c0c5028e39aa004c0031a0600246cf89491bd5009e13081f701f6061c3cc401384aa094c0058017004e38cc8c08013014608bc27f873d03f208fc02185d90bbe007c20f8119048e2a4c018801d01e20d9c0b98a5e80630aa40184043802e095400580270026028c02182790b99010e00b800b04a6009c009859104aa08bc11f81fb0e7a0b5408481690f6a010c227813508fe2a5c77340438016005c2b591811c660a1c08c8247053e)) (q (ReplayFast.packedGroup 5 0x3e0008254801b0004434400b800225a2003c00112a100160008966800722d4000c013070e004c01280130706001400080130132000c07380d102360044786813f000e2df41174007a04e134c4fb88e902920dba001c013070e004c012800100220de409f820f16a606c40378bcd0005001600081ae80070164028804301ce06bc30a8033118a019423d84f10c1200f41fb800700a500060008013010e004c1c180010236000c1948005008e003405540058002000c083801303223c34194811b013e0ac41bc813f045e001403b80a70e7e02bc4718a0b112a26e40f38a0c800b04fc000822f020e000c00981911e1a027c1bc80211e4202c4232870a8007004c000809f020e0644194800301460272001c01306f2000408d80db013e002c083813f000a282c1dd86351cce000a002c01306f2000408d80db013e002c0838931137206f405b400180260e1c0098379013e005c3cb8023001e122c006808500f200fc1d88061002a17842e585dd05a20cc405785490b6e037c158805b00e6000411588e3000a26dc38186a5022e009a00ac0130f2e003c1bc8017001a0214030805d027e0cfc16a805b017a08744fd400f8026027c00a831b0bc2008c00b82b109c201d400c8227092200d4007891c80330054009809f063617842db879706f204fc107822f00f200fc1d883ab05a202bc2a48001031a060c02a4001800200b45f5801c802b004c0c88797002e027c158837909c204fc107807500360b541458b490032173401180df1fce02bc0808a0b033a1c0c38386c90d62015c00a802b005a00740178039006620341ef401b8026008c15884e1037605447d5807b1966012a00bc01306f2005c192809f027e1e5c01885e106e20a1416a80c100fe042405a806d0712006c01440318026027c1bc812500461e5c00b832509160ac427080c1006e13ac50581a1220e1c0c3648057009606ec06c8030806f004c04f801706f204940118797027e122c15884e1050a0b5400c8a0b0342441c38186c900ae00c601a88e300e2009e44c82f71105006e030822e802f008c00b80131f56027c1bc85e1024a007c09f82b109c202cc50591070e061b2402b8035031a0c640e480c5066e07f43b3804e802f004c1c1801306f2027c01182b109c204947d582d50142282c88387030d92015c01a8015911201c447140138036004c1c2801502fa403c8e740138026005c0d2801b027e005408d802701ae2fd4051808b11d208bc24680ba804f005459a401780363fe400980170cea006c112811b1efa16e40c08bf500fa1b440698044802f006c0098015002e15b401880a5023616e442180450b62) (ReplayFast.packedGroup 3 0x416180090006003c1618225001e020c00280211001001600780831e1a006a001c00f00020b0c0048225020e13840068005000e067c0014007803219ac006800300e203f400340018002024c00983870126031c3d540018002002c1c3801280170e0c000c001001e004c001817d05720b14003923d0009000600c8001003e001400184e7058a01a2000c003001e00640058667001a0004038838502da2fd415c82c500c6001c002801d029205042b68499002a004400b81670bde151a000c001242500860008048803b00040a6401b8002106a00cc00112c9005e00088fc802b000425340138002075a008c0011fbd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28184 : (runProg 6 (evenMask 217) (s28184,get4 s28184 0) p28184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h44 h48 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4440 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R (R (R Z5833 u48 48) u103 103) u112 112),Z1063,Z1063⟩,⟨Z2155,(R Z6756 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3163 127),Z7322,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4838 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6088,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2524 49),(R Z6890 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7633 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),(R Z5095 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1515,Z6316,Z1515,Z1515⟩,⟨(R u113 Z2733 113),(R Z7049 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,Z7793,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5517 u26 26) u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1860 100),Z6600,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2998,(R Z7190 u82 82),Z2998,Z2998⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4628 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5872 u120 120),Z1095,Z1095⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6782 u94 94),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3201,Z7359,Z3201,Z3201⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4900 u48 48) u72 72) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1375,Z6139,Z1375,Z1375⟩,⟨Z2541,(R Z6914 u82 82),Z2541,Z2541⟩,⟨Z3420,Z7664,Z3420,Z3420⟩⟩,⟨⟨(R Z591 u44 44),(R Z5141 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1628 u24 24),Z6456,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2797,Z7097,Z2797,Z2797⟩,⟨Z3663,(R Z7848 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5577 u26 26) u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6668,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3037 63),(R Z7225 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4710 u48 48) u112 112) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1161 88),Z5992,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2342,(R Z6829 u94 94),Z2342,Z2342⟩,⟨(R u63 Z3244 63),Z7432,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4972 u26 26) u76 76) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1412 20),(R (R Z6192 u82 82) u94 94),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2575 113),Z6970,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7695 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z687,(R (R Z5189 u48 48) u112 112),Z687,Z687⟩,⟨Z1712,(R Z6520 u94 94),Z1712,Z1712⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7132 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3733⟩,⟨⟨Z961,(R (R Z5649 u48 48) u112 112),Z961,Z961⟩,⟨(R u102 Z1968 102),Z6704,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3096 u44 44),(R (R Z7245 u82 82) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4764 u48 48) u72 72) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,Z6031,Z1262,Z1262⟩,⟨Z2384,Z6857,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z7567 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z463,(R (R (R (R Z5032 u48 48) u76 76) u103 103) u112 112),Z463,Z463⟩,⟨Z1471,(R Z6232 u82 82),Z1471,Z1471⟩,⟨Z2647,Z7000,Z2647,Z2647⟩,⟨Z3557,(R Z7743 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5404 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1800 100),Z6560,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2952 113),Z7167,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3810⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5728 u48 48) u103 103) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2109,Z6732,Z2109,Z2109⟩,⟨Z3117,(R Z7282 u82 82),Z3117,Z3117⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4456 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1072,(R Z5846 u106 106),Z1072,Z1072⟩,⟨(R Z2212 u44 44),(R Z6761 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R Z7338 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4852 u72 72) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6099,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2528 113),Z6898,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7639 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5108 u26 26) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1522 u26 26),Z6412,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2744 113),(R Z7057 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7817,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5528 u26 26) u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1864 100),Z6615,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z3009,(R Z7196 u82 82),Z3009,Z3009⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4644 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1106 88),Z5955,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2303,Z6791,Z2303,Z2303⟩,⟨Z3215,Z7387,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4914 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,(R Z6152 u44 44),Z1389,Z1389⟩,⟨(R u49 Z2545 49),Z6922,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z7678 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5168 u48 48) u103 103) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),(R Z6475 u44 44),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2806,Z7114,Z2806,Z2806⟩,Z3670⟩,⟨⟨Z811,Z5587,Z811,Z811⟩,⟨(R u102 Z1956 102),(R Z6679 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3051 127),(R Z7230 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4034 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4718 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,Z6000,Z1181,Z1181⟩,⟨Z2347,(R (R Z6834 u44 44) u94 94),Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z7440 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4980 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1424,(R Z6200 u82 82),Z1424,Z1424⟩,⟨(R u49 Z2610 49),Z6980,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R Z7720 u94 94),Z3510,Z3510⟩⟩,⟨⟨Z691,(R Z5329 u26 26),Z691,Z691⟩,⟨(R Z1736 u36 36),(R Z6528 u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2912,Z7136,Z2912,Z2912⟩,Z3741⟩,⟨⟨(R Z966 u84 84),Z5661,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,Z6713,Z1989,Z1989⟩,⟨Z3105,(R Z7249 u82 82),Z3105,Z3105⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4795 u48 48) u72 72) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1268,Z6040,Z1268,Z1268⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6873,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7585 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1493,Z6248,Z1493,Z1493⟩,⟨(R u100 Z2681 100),(R Z7029 u44 44),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3575,Z7756,Z3575,Z3575⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5414 u48 48) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1846 100),Z6571,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2958 113),Z7172,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R (R Z5739 u48 48) u112 112),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2131 u106 106),Z6740,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3121,(R (R Z7286 u44 44) u82 82),Z3121,Z3121⟩,(R (R Z4356 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4484 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R (R Z5853 u48 48) u112 112),Z1081,Z1081⟩,⟨Z2229,Z6767,Z2229,Z2229⟩,⟨Z3191,Z7342,Z3191,Z3191⟩⟩,⟨⟨Z247,(R (R (R (R Z4879 u48 48) u72 72) u103 103) u112 112),Z247,Z247⟩,⟨Z1350,Z6112,Z1350,Z1350⟩,⟨(R u113 Z2532 113),(R Z6902 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R Z7647 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z557 79),(R Z5120 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6432 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2768,(R Z7063 u44 44),Z2768,Z2768⟩,⟨Z3637,Z7837,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z753 79),(R Z5540 u26 26),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),Z6623,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3015 u106 106),(R Z7200 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5964 u82 82),Z1129,Z1129⟩,⟨Z2326,(R Z6818 u94 94),Z2326,Z2326⟩,⟨(R Z3226 u94 94),Z7392,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4938 u26 26) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,Z6164,Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z6934,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7118 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5606,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1960 102),(R Z6688 u44 44),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3062 127),(R Z7235 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4732,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),Z6015,(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2358,(R Z6838 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7450,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4990 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1443 u76 76),(R (R Z6215 u44 44) u82 82),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2623 113),(R Z6988 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R Z7725 u44 44) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z697,(R (R Z5348 u48 48) u112 112),Z697,Z697⟩,⟨Z1765,Z6539,Z1765,Z1765⟩,⟨(R u49 Z2926 49),Z7159,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3756⟩,⟨⟨(R u20 Z973 20),(R Z5692 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨Z3109,(R Z7254 u82 82),Z3109,Z3109⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4813 u26 26) u72 72),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1283,Z6067,Z1283,Z1283⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6877 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7594,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z502,(R (R (R Z5052 u48 48) u76 76) u112 112),Z502,Z502⟩,⟨(R Z1497 u94 94),Z6264,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2706 49),Z7036,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7760 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5450 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1852 100),(R Z6584 u44 44),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2986,(R (R Z7177 u82 82) u94 94),Z2986,Z2986⟩,Z3830⟩,⟨⟨Z1045,(R (R Z5749 u48 48) u112 112),Z1045,Z1045⟩,⟨Z2141,Z6745,Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z7290 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4396 u26 26) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,(R (R Z5865 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2238,Z6775,Z2238,Z2238⟩,⟨Z3197,(R Z7351 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4888 u72 72) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1366,Z6131,Z1366,Z1366⟩,⟨(R u113 Z2537 113),(R Z6908 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7655 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R Z587 u44 44),(R Z5131 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6446,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2787 102),(R Z7071 u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3644,(R Z7844 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z5568 u26 26) u48 48) u106 106) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1905 102),(R Z6655 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3024 63),(R Z7217 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4680 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R Z5985 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2330,Z6825,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7422,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4951 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u20 Z1402 20),(R Z6176 u82 82),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2569 113),(R Z6941 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,(R Z7691 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5179 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6504 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7127 u94 94),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3716⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6696,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3073,(R (R Z7240 u82 82) u94 94),Z3073,Z3073⟩,(R (R Z4093 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4754 u26 26) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1247,Z6023,Z1247,Z1247⟩,⟨(R (R Z2372 u38 38) u48 48),Z6844,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3258 127),(R Z7479 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5001 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z6224 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2634 113),Z6995,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7730 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z708,(R Z5397 u106 106),Z708,Z708⟩,⟨(R Z1787 u36 36),(R Z6552 u44 44),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2940 113),(R Z7163 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩,⟨⟨(R u20 Z980 20),(R (R Z5703 u48 48) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2096,Z6727,Z2096,Z2096⟩,⟨Z3113,(R Z7268 u82 82),Z3113,Z3113⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4825 u26 26) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,Z6080,Z1317,Z1317⟩,⟨(R u49 Z2515 49),Z6882,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7623 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5081 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1508,Z6284,Z1508,Z1508⟩,⟨Z2724,(R (R Z7042 u82 82) u94 94),Z2724,Z2724⟩,⟨Z3602,Z7765,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5503 u48 48) u112 112) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6592,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2990 u26 26),(R Z7184 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3848⟩,⟨⟨Z1052,(R (R (R (R Z5819 u48 48) u103 103) u106 106) u112 112),Z1052,Z1052⟩,⟨Z2145,(R Z6751 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z7297,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4418 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4444 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,(R (R (R Z5834 u48 48) u103 103) u112 112),Z1064,Z1064⟩,⟨Z2156,(R Z6758 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z7331,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4842 u72 72) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6091,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2525 113),Z6891,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z7635 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5098 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1516,Z6328,Z1516,Z1516⟩,⟨(R u113 Z2738 113),(R Z7050 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,Z7796,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z744 79),(R Z5519 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6608,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z3002,(R (R Z7191 u82 82) u94 94),Z3002,Z3002⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4634 u48 48) u103 103) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,Z5882,Z1096,Z1096⟩,⟨Z2295,Z6783,Z2295,Z2295⟩,⟨Z3208,Z7360,Z3208,Z3208⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4907 u26 26) u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1376,Z6140,Z1376,Z1376⟩,⟨(R u49 Z2542 49),(R Z6915 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z7666,Z3432,Z3432⟩⟩,⟨⟨Z618,(R (R Z5144 u48 48) u112 112),Z618,Z618⟩,⟨Z1629,Z6460,Z1629,Z1629⟩,⟨(R u102 Z2798 102),(R Z7107 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3665,Z7850,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5581 u26 26) u48 48) u112 112) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6672,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7226 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z3994 u26 26) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4712 u48 48) u112 112) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),Z5995,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2343,(R Z6830 u94 94),Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z7433,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R (R (R (R Z4975 u26 26) u48 48) u76 76) u112 112),Z406,Z406⟩,⟨Z1413,(R Z6195 u82 82),Z1413,Z1413⟩,⟨(R Z2593 u82 82),(R Z6971 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,(R Z7696 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z688,(R Z5191 u120 120),Z688,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6521 u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7133,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3735⟩,⟨⟨Z962,(R Z5656 u106 106),Z962,Z962⟩,⟨(R u102 Z1969 102),Z6707,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3099,(R (R Z7246 u82 82) u94 94),Z3099,Z3099⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4767 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,Z6032,Z1264,Z1264⟩,⟨(R u102 Z2394 102),(R Z6858 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3264,(R Z7573 u44 44),Z3264,Z3264⟩⟩,⟨⟨Z472,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z472,Z472⟩,⟨Z1490,Z6236,Z1490,Z1490⟩,⟨(R u20 Z2654 20),Z7026,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3559,Z7744,Z3559,Z3559⟩⟩,⟨⟨Z719,(R (R Z5408 u48 48) u112 112),Z719,Z719⟩,⟨(R u100 Z1801 100),Z6563,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2953 113),Z7168,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R (R (R Z5734 u48 48) u106 106) u112 112),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2121,Z6736,Z2121,Z2121⟩,⟨Z3118,(R (R Z7283 u44 44) u82 82),Z3118,Z3118⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4460 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1074,(R (R (R (R Z5847 u48 48) u106 106) u112 112) u120 120),Z1074,Z1074⟩,⟨Z2218,(R Z6762 u82 82),Z2218,Z2218⟩,⟨Z3177,Z7339,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4855 u48 48) u72 72) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R Z6103 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2529 113),Z6899,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7640 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5111 u26 26) u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1526 u26 26),Z6416,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2745 113),Z7058,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7833 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z5531 u26 26),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1868 100),Z6616,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z3012 u106 106),(R (R Z7197 u44 44) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4648 u103 103),Z35,Z35⟩,⟨Z1112,Z5956,Z1112,Z1112⟩,⟨Z2304,(R Z6807 u94 94),Z2304,Z2304⟩,⟨Z3220,(R Z7388 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,Z6156,Z1390,Z1390⟩,⟨(R u49 Z2546 49),(R Z6927 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R Z7679 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z645 79),(R Z5171 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1650 88),(R Z6476 u44 44),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2814 63),Z7115,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5594 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6680 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3056 127),(R Z7232 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4036 u48 48) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4720 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1210 88),Z6008,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2348,(R Z6835 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z7441 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4984 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R Z6203 u82 82),Z1427,Z1427⟩,⟨Z2619,Z6981,Z2619,Z2619⟩,⟨Z3512,(R Z7722 u94 94),Z3512,Z3512⟩⟩,⟨⟨Z694,(R (R Z5333 u26 26) u106 106),Z694,Z694⟩,⟨(R Z1737 u38 38),(R Z6531 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2917 49),Z7146,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3742⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5683 u48 48) u103 103) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,(R Z6714 u82 82),Z1990,Z1990⟩,⟨Z3106,(R Z7251 u82 82),Z3106,Z3106⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4797 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,(R Z6059 u94 94),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6874 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7586 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1494 u94 94),Z6255,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u100 Z2687 100),Z7032,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3577,Z7757,Z3577,Z3577⟩⟩,⟨⟨(R Z723 u94 94),(R Z5418 u26 26),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6572,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2961,(R Z7173 u82 82),Z2961,Z2961⟩,Z3826⟩,⟨⟨Z1023,(R (R Z5743 u48 48) u112 112),Z1023,Z1023⟩,⟨(R Z2133 u106 106),Z6742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3122,(R Z7287 u82 82),Z3122,Z3122⟩,(R Z4372 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4498 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R (R Z5859 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2231,(R Z6768 u94 94),Z2231,Z2231⟩,⟨Z3194,(R Z7343 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z261,(R (R (R Z4880 u72 72) u103 103) u120 120),Z261,Z261⟩,⟨Z1351,Z6120,Z1351,Z1351⟩,⟨(R u113 Z2533 113),(R Z6905 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,Z7648,Z3394,Z3394⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5123 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6435,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2775,Z7064,Z2775,Z2775⟩,⟨Z3639,Z7839,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z755 79),(R Z5541 u26 26),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),Z6624,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3016 u106 106),(R Z7201 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1150 u24 24),Z5968,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2327,Z6819,Z2327,Z2327⟩,⟨(R Z3227 u94 94),Z7395,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4939 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1399 20),Z6166,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2550 49),(R Z6935 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7685,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5175 u106 106) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6495 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7123 u44 44) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5607,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6691,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3063 127),(R Z7236 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4066 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4737 u26 26) u72 72) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),Z6016,(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2367,Z6840,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z7451,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4991 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6216 u44 44) u82 82),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2624 113),(R Z6989 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7726 u44 44) u94 94),Z3524,Z3524⟩⟩,⟨⟨Z702,Z5350,Z702,Z702⟩,⟨Z1782,Z6540,Z1782,Z1782⟩,⟨(R u49 Z2927 49),Z7160,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3763⟩,⟨⟨(R u20 Z974 20),(R (R Z5694 u48 48) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2084,(R Z6720 u94 94),Z2084,Z2084⟩,⟨Z3110,(R Z7255 u82 82),Z3110,Z3110⟩,Z4184⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4815 u26 26) u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1285,Z6068,Z1285,Z1285⟩,⟨(R u49 Z2509 49),Z6878,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z7596,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1502,Z6272,Z1502,Z1502⟩,⟨(R u49 Z2707 49),(R Z7037 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R Z7761 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5460 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1853 100),Z6587,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2987 u26 26),(R Z7178 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3831⟩,⟨⟨Z1046,(R Z5751 u120 120),Z1046,Z1046⟩,⟨Z2142,Z6747,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R Z7291 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4400 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4538 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,(R (R (R Z5869 u48 48) u112 112) u120 120),Z1086,Z1086⟩,⟨Z2240,Z6776,Z2240,Z2240⟩,⟨Z3198,Z7356,Z3198,Z3198⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4894 u48 48) u72 72) u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1369,Z6132,Z1369,Z1369⟩,⟨(R u113 Z2538 113),(R Z6911 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z7661,Z3412,Z3412⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5134 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6448,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2788,Z7072,Z2788,Z2788⟩,⟨Z3645,(R Z7845 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5569 u26 26) u106 106) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1906 102),(R Z6656 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3025 63),(R (R Z7222 u44 44) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4696 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1156 88),(R Z5987 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2331,Z6826,Z2331,Z2331⟩,⟨(R u63 Z3235 63),(R Z7423 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),(R Z6184 u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2570 113),Z6942,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R (R Z7692 u44 44) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z669,(R (R Z5183 u48 48) u112 112),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6512 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2860,Z7128,Z2860,Z2860⟩,Z3718⟩,⟨⟨Z917,(R Z5636 u106 106),Z917,Z917⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6699,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3082,(R (R Z7242 u82 82) u94 94),Z3082,Z3082⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4756 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1248,Z6024,Z1248,Z1248⟩,⟨(R Z2373 u38 38),Z6845,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3259 127),(R Z7480 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z6227 u82 82),Z1452,Z1452⟩,⟨(R u113 Z2635 113),Z6997,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R Z7731 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z710,(R Z5398 u106 106),Z710,Z710⟩,⟨(R Z1788 u36 36),Z6555,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2943 113),(R Z7164 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3774⟩,⟨⟨(R u20 Z984 20),(R (R Z5704 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2104,Z6728,Z2104,Z2104⟩,⟨Z3114,(R Z7269 u82 82),Z3114,Z3114⟩,(R (R Z4298 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4831 u72 72) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1318,(R Z6083 u44 44),Z1318,Z1318⟩,⟨(R u49 Z2518 49),(R Z6884 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7626 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u106 106),Z5083,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1509,Z6288,Z1509,Z1509⟩,⟨(R u113 Z2727 113),(R Z7043 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3603,Z7766,Z3603,Z3603⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5504 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6595,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2991 u26 26),(R Z7185 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3854⟩,⟨⟨Z1053,(R (R (R Z5824 u48 48) u103 103) u112 112),Z1053,Z1053⟩,⟨Z2146,(R Z6752 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z7304,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4419 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4448,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1070,Z1070⟩,⟨Z2189,(R (R Z6759 u44 44) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7332 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4845 u48 48) u72 72) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1338 u82 82),Z6092,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2526 113),Z6895,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z7637 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z525 15),(R Z5103 u26 26),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1520,Z6344,Z1520,Z1520⟩,⟨(R u113 Z2739 113),(R Z7051 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,Z7804,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),(R Z5521 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6611 u44 44),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z3004,(R Z7192 u82 82),Z3004,Z3004⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4636 u48 48) u103 103) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u24 24),(R Z5934 u44 44),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2300,(R Z6788 u44 44),Z2300,Z2300⟩,⟨Z3209,Z7361,Z3209,Z3209⟩⟩,⟨⟨(R Z294 u72 72),(R Z4909 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1382,Z6148,Z1382,Z1382⟩,⟨(R u49 Z2543 49),(R Z6916 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z7673 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),(R Z5145 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),Z6472,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2799 102),Z7108,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3666,Z7852,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5582 u26 26) u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6675 u44 44),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3049 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4714 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1165 88),Z5996,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2344,(R Z6831 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z7434 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4977 u26 26) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1414 20),(R Z6196 u82 82),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2597 49),(R Z6977 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7709 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z689,Z5192,Z689,Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6524 u94 94),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7134,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3737⟩,⟨⟨(R Z964 u84 84),(R (R Z5659 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1970 102),Z6708,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3100,(R (R Z7247 u82 82) u94 94),Z3100,Z3100⟩,(R Z4134 u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4785 u26 26) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,(R Z6035 u82 82),Z1265,Z1265⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6869 u44 44),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z7577,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z5040 u76 76) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1491,Z6243,Z1491,Z1491⟩,⟨(R u20 Z2656 20),(R Z7027 u44 44),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3560,(R Z7754 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5412 u48 48) u112 112) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1817 u103 103),Z6567,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2955 113),Z7169,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3816⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z5736 u106 106),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2125,(R Z6737 u94 94),Z2125,Z2125⟩,⟨Z3119,(R (R Z7284 u44 44) u82 82),Z3119,Z3119⟩,(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1075,Z1075⟩,⟨Z2219,(R Z6763 u82 82),Z2219,Z2219⟩,⟨Z3182,Z7340,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z239 65),(R Z4857 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z6104 u82 82),Z1343,Z1343⟩,⟨(R u113 Z2530 113),Z6900,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7641 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5112 u26 26) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6420,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2750,Z7060,Z2750,Z2750⟩,⟨Z3632,(R Z7835 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5535 u26 26) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z6619,Z1885,Z1885⟩,⟨Z3013,(R Z7198 u82 82),Z3013,Z3013⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4652 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1118 88),Z5960,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2313,Z6808,Z2313,Z2313⟩,⟨Z3224,(R Z7389 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z317 15),(R Z4919 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1392,Z6159,Z1392,Z1392⟩,⟨(R u49 Z2547 49),Z6929,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,(R Z7680 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z646 79),(R Z5172 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1652 88),Z6480,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u63 Z2815 63),Z7116,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1958 102),(R Z6683 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3057 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4724 u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z6011 u44 44),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2354,(R Z6836 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z7442 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1433,(R Z6204 u82 82),Z1433,Z1433⟩,⟨(R u113 Z2621 113),(R Z6982 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3515,(R (R Z7723 u44 44) u94 94),Z3515,Z3515⟩⟩,⟨⟨Z695,(R (R (R Z5336 u26 26) u48 48) u112 112),Z695,Z695⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6535,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2920 49),(R Z7147 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3745⟩,⟨⟨Z969,(R Z5686 u103 103),Z969,Z969⟩,⟨(R Z2001 u40 40),Z6715,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3107,(R (R Z7252 u44 44) u82 82),Z3107,Z3107⟩,(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4798 u72 72),Z139,Z139⟩,⟨Z1277,Z6063,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6875 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7587 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z5050 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1495 u94 94),Z6256,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2695 u84 84) u120 120),Z7033,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3578,Z7758,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5427 u26 26) u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6580,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2965,(R Z7175 u82 82),Z2965,Z2965⟩,Z3828⟩,⟨⟨Z1037,(R (R (R Z5747 u48 48) u112 112) u120 120),Z1037,Z1037⟩,⟨(R Z2134 u106 106),(R Z6743 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3123,(R Z7288 u82 82),Z3123,Z3123⟩,(R Z4374 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4500 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1083,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1083,Z1083⟩,⟨Z2236,Z6769,Z2236,Z2236⟩,⟨Z3195,(R (R Z7348 u44 44) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R (R Z4885 u48 48) u72 72) u106 106) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1362,Z6124,Z1362,Z1362⟩,⟨(R u113 Z2534 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7649,Z3395,Z3395⟩⟩,⟨⟨Z579,Z5126,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6440,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2776 u38 38),Z7065,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3641,Z7841,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5559 u26 26) u103 103) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z6627,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3017 u106 106),(R Z7215 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4672 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1151 u24 24),Z5972,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2328,Z6821,Z2328,Z2328⟩,⟨(R Z3228 u94 94),Z7396,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4948 u48 48) u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,Z6168,Z1400,Z1400⟩,⟨(R u49 Z2551 49),Z6936,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7687,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),(R Z5176 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6496 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7125 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5628 u48 48) u103 103) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6692,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3068,(R Z7237 u82 82),Z3068,Z3068⟩,(R (R Z4068 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),Z6019,(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6842,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3256 127),Z7452,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6219 u82 82),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2632 113),(R Z6990 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7727 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z704,(R (R Z5359 u48 48) u112 112),Z704,Z704⟩,⟨Z1783,Z6548,Z1783,Z1783⟩,⟨(R u49 Z2930 49),Z7161,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3765⟩,⟨⟨(R u20 Z978 20),(R (R Z5698 u48 48) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2087,Z6721,Z2087,Z2087⟩,⟨Z3111,(R Z7256 u82 82),Z3111,Z3111⟩,Z4188⟩⟩,⟨⟨⟨Z194,(R (R (R Z4819 u26 26) u72 72) u106 106),Z194,Z194⟩,⟨Z1286,Z6071,Z1286,Z1286⟩,⟨(R u49 Z2510 49),Z6880,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),Z7611,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5056 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1503,(R Z6276 u44 44),Z1503,Z1503⟩,⟨(R u49 Z2712 49),(R Z7038 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3596,(R Z7762 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5484 u48 48) u103 103) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1854 100),Z6588,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2988 u26 26),(R Z7180 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3832⟩,⟨⟨Z1048,Z5752,Z1048,Z1048⟩,⟨Z2143,(R Z6748 u82 82),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z7292 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4406 u26 26) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4540 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R (R Z5870 u48 48) u112 112) u120 120),Z1093,Z1093⟩,⟨Z2241,Z6777,Z2241,Z2241⟩,⟨Z3199,(R Z7357 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z290,(R (R (R (R Z4898 u48 48) u72 72) u112 112) u120 120),Z290,Z290⟩,⟨Z1370,Z6135,Z1370,Z1370⟩,⟨(R u113 Z2539 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3417,(R Z7662 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z589 u44 44),(R Z5135 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1606,(R Z6451 u94 94),Z1606,Z1606⟩,⟨(R u102 Z2789 102),Z7080,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3651,(R Z7846 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5571 u26 26) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1923 u103 103),Z6660,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z3031 63),(R Z7223 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4700 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),(R Z5988 u94 94),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2338,Z6827,Z2338,Z2338⟩,⟨(R u63 Z3236 63),(R Z7429 u44 44),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4966 u26 26) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,(R Z6188 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2572 113),Z6944,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7693 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z671,(R (R (R Z5187 u48 48) u112 112) u120 120),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6516 u44 44) u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2870,Z7129,Z2870,Z2870⟩,Z3722⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5647 u48 48) u112 112) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6700,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3086,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3086,Z3086⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4757 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1259 u26 26),Z6027,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2382 102),Z6846,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),(R Z7481 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5010 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R Z6228 u82 82),Z1455,Z1455⟩,⟨(R u113 Z2636 113),Z6998,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R Z7732 u94 94),Z3543,Z3543⟩⟩,⟨⟨Z712,(R (R (R Z5399 u48 48) u106 106) u112 112),Z712,Z712⟩,⟨(R Z1789 u36 36),Z6556,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2946 113),(R Z7165 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3792⟩,⟨⟨(R u20 Z985 20),(R Z5706 u120 120),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2105,Z6729,Z2105,Z2105⟩,⟨Z3115,(R (R Z7278 u44 44) u82 82),Z3115,Z3115⟩,(R (R Z4300 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4832 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,(R Z6084 u44 44),Z1324,Z1324⟩,⟨(R u49 Z2520 49),Z6885,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3320,Z7631,Z3320,Z3320⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5084 u48 48) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1510,Z6292,Z1510,Z1510⟩,⟨(R u113 Z2731 113),(R Z7047 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7767,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5505 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1858 100),Z6596,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2992,(R Z7186 u82 82),Z2992,Z2992⟩,Z3860⟩,⟨⟨Z1057,(R (R (R Z5828 u48 48) u103 103) u112 112),Z1057,Z1057⟩,⟨Z2153,(R (R Z6753 u82 82) u94 94),Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z7305,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4420 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4454 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1071,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1071,Z1071⟩,⟨(R Z2210 u44 44),(R Z6760 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),Z7333,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4848 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6095,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),(R Z6896 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R Z7638 u44 44) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z531 15),(R Z5104 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1521 u26 26),Z6411,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2743 113),(R Z7052 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,Z7814,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5525 u26 26) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6612 u44 44),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z3006,(R Z7194 u82 82),Z3006,Z3006⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4640 u103 103) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1105 88),Z5942,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2301,Z6790,Z2301,Z2301⟩,⟨Z3214,Z7371,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z308 15),(R Z4910 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R Z6151 u44 44),Z1388,Z1388⟩,⟨(R u49 Z2544 49),(R Z6921 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,Z7674,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z622 15),Z5146,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z6474 u44 44),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2801 u120 120),(R Z7113 u44 44),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3668⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z5583 u26 26) u48 48) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u102 Z1955 102),(R Z6676 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3050 127),(R Z7228 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4716 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5999,Z1167,Z1167⟩,⟨Z2345,(R Z6833 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R (R Z7439 u44 44) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4979 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1421,(R Z6199 u82 82),Z1421,Z1421⟩,⟨(R u49 Z2598 49),Z6979,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R (R Z7718 u44 44) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z690,(R Z5327 u26 26),Z690,Z690⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6527 u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7135,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3739⟩,⟨⟨(R Z965 u84 84),(R Z5660 u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1975 102),Z6711,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3101,(R Z7248 u82 82),Z3101,Z3101⟩,(R Z4136 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4792 u72 72) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1267,(R Z6036 u82 82),Z1267,Z1267⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7578 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z5041 u76 76) u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1492,Z6244,Z1492,Z1492⟩,⟨(R u20 Z2665 20),(R Z7028 u44 44),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3572,Z7755,Z3572,Z3572⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5413 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6568,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2956 113),Z7171,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3817⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5737 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2130 u106 106),Z6738,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3120,(R (R Z7285 u44 44) u82 82),Z3120,Z3120⟩,(R (R Z4354 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4468,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1076,Z1076⟩,⟨Z2225,Z6764,Z2225,Z2225⟩,⟨Z3186,Z7341,Z3186,Z3186⟩⟩,⟨⟨Z244,(R Z4858 u72 72),Z244,Z244⟩,⟨Z1349,Z6108,Z1349,Z1349⟩,⟨(R u113 Z2531 113),(R Z6901 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7646,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z556 79),(R Z5114 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6428,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,Z7062,Z2753,Z2753⟩,⟨Z3635,(R Z7836 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5538 u26 26) u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z6620,Z1886,Z1886⟩,⟨(R Z3014 u106 106),(R Z7199 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4656 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5963 u82 82),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2318,Z6817,Z2318,Z2318⟩,⟨(R Z3225 u94 94),(R Z7391 u44 44),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4920 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,Z6160,Z1393,Z1393⟩,⟨(R u49 Z2548 49),Z6930,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R Z7681 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z647 79),(R Z5173 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u94 94),Z6484,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2820 63),Z7117,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5604 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),(R Z6684 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3061 127),(R Z7234 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4728 u120 120),Z88,Z88⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z6012 u44 44),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2355,(R Z6837 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7448 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4989 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6212 u82 82),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2622 113),(R (R Z6987 u44 44) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7724 u44 44) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z696,(R Z5339 u26 26),Z696,Z696⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6536,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2921 49),(R Z7158 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3746⟩,⟨⟨(R u20 Z972 20),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2002 u40 40),Z6716,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3108,(R Z7253 u82 82),Z3108,Z3108⟩,(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4809 u48 48) u72 72) u112 112),Z141,Z141⟩,⟨Z1282,Z6064,Z1282,Z1282⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6876 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7592 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z491,(R (R (R (R Z5051 u48 48) u76 76) u112 112) u120 120),Z491,Z491⟩,⟨(R Z1496 u94 94),Z6260,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2700,Z7034,Z2700,Z2700⟩,⟨Z3579,(R Z7759 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z727 15),Z5441,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6583 u44 44),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2977,(R Z7176 u82 82),Z2977,Z2977⟩,Z3829⟩,⟨⟨Z1038,(R (R Z5748 u48 48) u112 112),Z1038,Z1038⟩,⟨Z2135,Z6744,Z2135,Z2135⟩,⟨Z3124,(R Z7289 u82 82),Z3124,Z3124⟩,(R (R Z4392 u26 26) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4504 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R (R Z5864 u48 48) u112 112),Z1084,Z1084⟩,⟨Z2237,(R Z6774 u44 44),Z2237,Z2237⟩,⟨Z3196,(R Z7350 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z281,(R (R Z4887 u72 72) u106 106),Z281,Z281⟩,⟨Z1364,(R Z6128 u94 94),Z1364,Z1364⟩,⟨(R u113 Z2535 113),(R Z6907 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7651,Z3397,Z3397⟩⟩,⟨⟨Z586,(R Z5130 u103 103),Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6444,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2778 u38 38),Z7067,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3642,(R Z7843 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z758,(R (R (R (R Z5562 u26 26) u48 48) u103 103) u112 112),Z758,Z758⟩,⟨(R Z1896 u38 38),Z6628,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3018,(R (R Z7216 u82 82) u94 94),Z3018,Z3018⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4678 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),Z5984,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2329,(R Z6824 u44 44),Z2329,Z2329⟩,⟨(R Z3229 u94 94),(R Z7412 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4950 u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R Z6172 u82 82),Z1401,Z1401⟩,⟨(R u113 Z2568 113),Z6940,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3463,(R Z7689 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z658 79),(R Z5177 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6500 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7126 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5632 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6695,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3071,(R (R Z7238 u82 82) u94 94),Z3071,Z3071⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z4747 u48 48) u72 72) u76 76) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1235,Z6020,Z1235,Z1235⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6843 u44 44),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3257 127),Z7477,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5000 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6220 u82 82),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2633 113),(R Z6991 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,(R Z7728 u94 94),Z3528,Z3528⟩⟩,⟨⟨Z706,(R (R Z5369 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1786 u36 36),(R Z6551 u44 44),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2932 49),Z7162,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3771⟩,⟨⟨(R u20 Z979 20),(R (R (R Z5702 u48 48) u112 112) u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2095,(R Z6726 u44 44),Z2095,Z2095⟩,⟨Z3112,(R (R Z7267 u44 44) u82 82),Z3112,Z3112⟩,(R Z4258 u26 26)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z4822 u26 26) u48 48) u72 72) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z6079,Z1287,Z1287⟩,⟨(R u49 Z2511 49),Z6881,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7621,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5076,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1504,Z6280,Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R Z7041 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,Z7763,Z3598,Z3598⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6591,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z2989 u26 26),(R (R Z7183 u44 44) u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3847⟩,⟨⟨Z1051,(R (R Z5817 u103 103) u106 106),Z1051,Z1051⟩,⟨Z2144,(R Z6749 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z7296 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4408 u26 26) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4624 u103 103) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1094,(R (R Z5871 u48 48) u112 112),Z1094,Z1094⟩,⟨(R u100 Z2276 100),Z6778,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3200,Z7358,Z3200,Z3200⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4899 u48 48) u72 72) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1371,Z6136,Z1371,Z1371⟩,⟨(R u113 Z2540 113),(R Z6913 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,Z7663,Z3418,Z3418⟩⟩,⟨⟨(R Z590 u44 44),Z5136,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1627 u24 24),Z6455,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u102 Z2796 102),Z7081,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3661,(R Z7847 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5573 u26 26) u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6664,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3036 63),(R Z7224 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z3959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1159 88),Z5991,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2340,Z6828,Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z7431,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4968 u26 26) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1411 20),(R (R Z6191 u82 82) u94 94),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2573 113),Z6945,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R Z7694 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z686,(R (R Z5188 u48 48) u112 112),Z686,Z686⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6519 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u40 40),Z7131,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3724⟩,⟨⟨Z960,(R (R Z5648 u48 48) u112 112),Z960,Z960⟩,⟨(R u102 Z1967 102),Z6703,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z3094 u44 44),(R (R Z7244 u82 82) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4761 u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1260 u26 26),Z6028,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2383 102),Z6847,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3262 127),Z7484,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z459,(R Z5011 u76 76),Z459,Z459⟩,⟨Z1470,(R Z6231 u82 82),Z1470,Z1470⟩,⟨Z2645,Z6999,Z2645,Z2645⟩,⟨Z3553,(R Z7736 u44 44),Z3553,Z3553⟩⟩,⟨⟨Z715,(R Z5401 u106 106),Z715,Z715⟩,⟨(R u100 Z1799 100),Z6559,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2947 113),(R Z7166 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3808⟩,⟨⟨(R u20 Z986 20),Z5707,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2108,(R Z6731 u82 82),Z2108,Z2108⟩,⟨Z3116,(R Z7279 u82 82),Z3116,Z3116⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4834 u48 48) u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z6087,Z1330,Z1330⟩,⟨(R u49 Z2521 49),Z6889,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3322,Z7632,Z3322,Z3322⟩⟩,⟨⟨Z512,Z5086,Z512,Z512⟩,⟨Z1514,Z6312,Z1514,Z1514⟩,⟨(R u113 Z2732 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,Z7768,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z742 79),(R Z5510 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1859 100),Z6599,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2995,(R Z7187 u82 82),Z2995,Z2995⟩,Z3861⟩,⟨⟨Z1058,(R (R (R (R Z5832 u48 48) u103 103) u112 112) u120 120),Z1058,Z1058⟩,⟨Z2154,(R Z6754 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z7321 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28184 ok28184)
