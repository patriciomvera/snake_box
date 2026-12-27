import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 9298167898639304491024) (lf 1564823) (lf 1564823)) (node (lf 129206375243915) (lf 14966489108) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846250155) (lf 891794094777925652) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11142328850567594852366) (lf 8855274910680699322396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787605) (lf 1004418177570586674) (lf 14832787605) (lf 14832787605)) (node (lf 16443662515) (lf 13288128548) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 138551552344088) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 113263388508236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 15838576735) (lf 15101305051) (lf 15101305051)) (node (lf 68726792364093) (lf 1062950674377441336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 963877535526600768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926681079912863791333380) (lf 8855419052257054507084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 111063962566726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 10805813393) (lf 14362001432) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468997) (lf 122608700391460) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091597) (lf 9002920916466635718676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 131954281660560) (lf 9298077833243826683932) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587159) (lf 108864469516348) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896983) (lf 97867675353126) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715085) (lf 1134996726765027356) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 1062972122370768988) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 909834881834975292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627475) (lf 927853684363739212) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 1004379691844468744) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 107761535320076) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 9002956974950468698186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 918844280247222296) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062962225558880396) (lf 134155384815652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194287) (lf 11408850980) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143965709) (lf 734172510832263184) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825623061) (lf 113261375242286) (lf 3825623061) (lf 3825623061)) (node (lf 12691792317210438467608) (lf 122608700555332) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798329) (lf 11409227818) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013756563) (lf 13690830915) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 9298059835337991585850) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695256) (lf 7231952413996934955016) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056431) (lf 720956) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 945830694914506760) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 120955675049996) (lf 16040911015) (lf 16040911015)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 95667980976156) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 1004411579963850794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 107756703416356) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537246853) (lf 548888) (lf 10537246853) (lf 10537246853)) (node (lf 7852236821) (lf 138550948364346) (lf 7852236821) (lf 7852236821)) (node (lf 8191345281055680184474) (lf 14966931530) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 909824987169898546) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1008913530592428078) (lf 3691175955) (lf 3691175955)) (node (lf 11806492703664705568800) (lf 9298239982621621616704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 134149546344456) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 7748542345840383574084) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 100065222246416) (lf 270351) (lf 270351)) (node (lf 127556839325832) (lf 14966423564) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789388489) (lf 91269397528596) (lf 132506789388489) (lf 132506789388489)) (lf 3195179)))) (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 8191210140627507527822) (lf 963856087935844376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1004423673115541524) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 81369766526996) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 16443482309) (lf 1062972119552196658) (lf 16443482309) (lf 16443482309)) (node (lf 16846315699) (lf 13556596772) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 13892968591) (lf 13892968591)) (node (lf 3825655833) (lf 131955086458956) (lf 3825655833) (lf 3825655833)) (node (lf 14832853197) (lf 115455096979538) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672121417788) (lf 108863999754296) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107194376) (lf 1008913531800387648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15369576645) (lf 9298239989218691383372) (lf 15369576645) (lf 15369576645)) (node (lf 7852597349) (lf 101164465455116) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 120959567364166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 16912449560) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601153036) (lf 1564708) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906676941) (lf 127553281785876) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 7718002739) (lf 8265105201110486532124) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215052822) (lf 14965997628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798700558169410289718) (lf 107763280150566) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1812111379) (lf 12215148598) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 7084387489496965791790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9298167940976811278492) (lf 76974940848136) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007735) (lf 990899676335603772) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 1008918479804039244) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 122604673597448) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 8707745985290935238668) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 134154512400466) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 1008916274136809496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1004410480183771174) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 891810587452260388) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797112474035109892) (lf 878307490117713936) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852236851) (lf 138550143057966) (lf 7852236851) (lf 7852236851)) (node (lf 104575551798932480008470554) (lf 1099000917779185732) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17248886969) (lf 8117396152626348228658) (lf 17248886969) (lf 17248886969))) (node (node (lf 1220629) (lf 14631067738) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 8265042170506912530496) (lf 516155) (lf 516155)) (node (lf 140752589668572) (lf 9127297032) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023647) (lf 16375513148) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 1004423672310235144) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 8707809035685718540300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 109961632350236) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 1004423674591936554) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1153054011731837160) (lf 5906071588) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7526974222789667537028) (lf 107215269134360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339772796967) (lf 117660629778496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 134152364916786) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 918836589504331834) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 8855355999663247949896) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 7748299120674179547148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105585) (lf 115461874925636) (lf 2105585) (lf 2105585))) (node (node (lf 516119) (lf 113259361976336) (lf 516119) (lf 516119)) (node (lf 58829979639883) (lf 1044957718492545036) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 7305712375291212873748) (lf 1925227) (lf 1925227)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1134992876326060056) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 122606955348004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144652) (lf 7453376399873705295892) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 900799099506311300) (lf 3506545) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581231) (lf 7896107269240841109532) (lf 1581231) (lf 1581231)) (node (lf 134155184259268) (lf 1004411580903374904) (lf 134155184259268) (lf 134155184259268)) (node (lf 8389566565) (lf 720932) (lf 8389566565) (lf 8389566565))) (node (node (lf 10035172900632860393480) (lf 918823944650850332) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12886417590) (lf 123159127523406) (lf 12886417590) (lf 12886417590)) (node (lf 121510733389981) (lf 1062964968028889170) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067180253) (lf 120958627840056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 918844286085726280) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 909804095509331980) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 9002956972751445442630) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 1080966172666970136) (lf 319523) (lf 319523)) (node (lf 130306960629963) (lf 122609640030244) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211051) (lf 9002956945263654748180) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 8855446047466539712540) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951382) (lf 891820491177246788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023607) (lf 120957419880486) (lf 2023607) (lf 2023607))) (node (node (lf 5570453523) (lf 12886237248) (lf 5570453523) (lf 5570453523)) (node (lf 4362575931) (lf 8265042165009354391606) (lf 4362575931) (lf 4362575931)) (node (lf 778327) (lf 882780298319003656) (lf 778327) (lf 778327)) (node (lf 909375) (lf 13288128572) (lf 909375) (lf 909375))) (node (node (lf 51129237069837) (lf 963883583041880142) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093634) (lf 122604673794056) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798663) (lf 9002902897670079692812) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 16375513176) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1008918473160097816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339913230) (lf 1004418176765280294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 1098976173398310948) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 963877532305375248) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094107685) (lf 123157516910646) (lf 4094107685) (lf 4094107685)) (node (lf 121510733439131) (lf 1004418178912763974) (lf 121510733439131) (lf 121510733439131)) (node (lf 135256306679992) (lf 97862440943666) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (node (lf 1564859) (lf 8855355995265201438784) (lf 1564859) (lf 1564859)) (node (lf 140752589668512) (lf 882780299661443080) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445859000902036996286) (lf 129749620555836) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 864770297587499024) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 122604942032908) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 8707854071681992327180) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3228003) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 119857237147676) (lf 1400973) (lf 1400973)) (node (lf 16309215443) (lf 122607492366386) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 891820483057057828) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 112163272884248) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 1564760) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 1098976173398622258) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1008908582051905594) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 9298122893429356281928) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 76969840771084) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 129755526299716) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319055) (lf 131951059927056) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 860285395295158292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 9002812830075578630164) (lf 8255266891) (lf 8255266891)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 12885426200) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 122607894986788) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 111060607123476) (lf 16175177963) (lf 16175177963))) (node (node (lf 109960827576452) (lf 3277173) (lf 109960827576452) (lf 109960827576452)) (node (lf 1581201) (lf 7896125283639350624284) (lf 1581201) (lf 1581201)) (node (lf 1098999269451923604) (lf 122607895248952) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 16375513124) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 1008895937198424092) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67623924949035) (lf 131955757547606) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 122610311200856) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131228) (lf 990893079266000952) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 981894683016511560) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 9298240000213807661152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 1044912086343712780) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 127556905664586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 963875879145439256) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 127556167467044) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 91263491948580) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 89620667195420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 102266258800686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348761) (lf 13154115652) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 828755793951522858) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 13422362691) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 8043645209526441345082) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 91268592222216) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 111056580591676) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 1004411577682149384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 8117477196528920117260) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3244381) (lf 1543577607) (lf 1543577607)) (node (lf 58827831894059) (lf 1008926169741606936) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 1062972118746890278) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723048) (lf 945857082320945188) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940485) (lf 1080953530431176720) (lf 9731940485) (lf 9731940485)) (node (lf 7852204069) (lf 109963645616186) (lf 7852204069) (lf 7852204069)) (node (lf 138003407855819) (lf 1062972120894373958) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 107764085456946) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910035) (lf 16912449603) (lf 1677910035) (lf 1677910035)) (node (lf 11806208975238779568160) (lf 8855401031261475225664) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827459) (lf 9127526408) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 108864805060676) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084556) (lf 8043483056850111528976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127556839325892) (lf 1004410478438940684) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175145191) (lf 9932406804) (lf 16175145191) (lf 16175145191)) (lf 3227943))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 13745036271623) (lf 13745036271623)) (node (lf 15839084684) (lf 7084387479601361141788) (lf 15839084684) (lf 15839084684)) (node (lf 133605361344659) (lf 1004411580500721714) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 1044942872669356068) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 119859854393368) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555702301) (lf 14967079004) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889361469) (lf 12348522552) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 8043744298613848326220) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1044912086343516172) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1044942872669519940) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 8855301925681393827856) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 122605479100436) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 7748461254658811691028) (lf 15906726091) (lf 15906726091)) (lf 3506491))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 10469212184) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 1004418175557320724) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 909808493555843092) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740205138888510980100) (lf 3244397) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 122607492595762) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 945864778902454308) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 10469269532) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977997) (lf 15839518828) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792889672658419804) (lf 1098979471933276216) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054144109948558278664) (lf 981890282822516800) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940559313576148996) (lf 9298140910026889052236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 93467883945996) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8707773038774536716358) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 12953329821) (lf 14630469656) (lf 12953329821) (lf 12953329821)) (node (lf 51132458639373) (lf 108864469516324) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 115458653700116) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 8043708243428550230044) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 122608834625596) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 828753594928267302) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805715081) (lf 1135014318951071772) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109995) (lf 131956428636256) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832738461) (lf 1099008066416705644) (lf 14832738461) (lf 14832738461)) (node (lf 1153060609204256988) (lf 13153894460) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698111123) (lf 963882483530252364) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 666607518017028104) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 7748515293456293724172) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 1062960569982320714) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 927851479636181016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 1004400584578973734) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 828760191729549348) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 10939924496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852204083) (lf 119858445107246) (lf 7852204083) (lf 7852204083)) (node (lf 1549287205854838808) (lf 1004423676336767044) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17248985321) (lf 127554758180906) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161240211) (lf 13825761358) (lf 14161240211) (lf 14161240211)) (node (lf 8389107741) (lf 9298167921729048674362) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095537184) (lf 101164197019656) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 14764703804) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 1080983770423492698) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745223) (lf 1004418174752014344) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 127552744914956) (lf 16577781959) (lf 16577781959)) (lf 3473695))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 100066027552796) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 1004413778987139114) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 108856349261860) (lf 16175177961) (lf 16175177961))) (node (node (lf 112710479093893) (lf 1597464) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852040213) (lf 109964048269376) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956933029675162) (lf 1004418179181199434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 8560199075189475590194) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 12953526433) (lf 7896125307828606435400) (lf 12953526433) (lf 12953526433)) (node (lf 876611) (lf 6789068428839538032652) (lf 876611) (lf 876611)) (node (lf 17249050865) (lf 909834882774548548) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 105562780467216) (lf 221207) (lf 221207)) (node (lf 127556839309448) (lf 1004418175020449804) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638241481) (lf 747678907909849108) (lf 15638241481) (lf 15638241481)) (lf 3244331)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 981870486713761816) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 1044916484390510612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930661) (lf 1098959680723976212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110510650499207) (lf 3375473) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 8855301932278463594524) (lf 11745419407) (lf 11745419407)) (node (lf 14832672917) (lf 1099000916571226162) (lf 14832672917) (lf 14832672917)) (node (lf 16309182643) (lf 945866977925742628) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 138552156323916) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 122609640079442) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 111063023042616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 9298167932724164952142) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 8117396131735627300876) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 1008911880453062800) (lf 927837185984806936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849541) (lf 778276) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 129752305074196) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 8265123215508996046876) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 127556167467068) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023667) (lf 108862791794726) (lf 2023667) (lf 2023667))) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 7527172397661583638574) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 1062957271447273532) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 1080976071694614604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007083520135) (lf 1004393985495842824) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 7453376395475658784780) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 14764703832) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 127005338427527) (lf 1135017065582231576) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435743043599) (lf 1004411579695415334) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 11945787428) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797112474236461060) (lf 900827137522073616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3422855189) (lf 105565330604086) (lf 3422855189) (lf 3422855189)) (node (lf 104576584825608357357961242) (lf 1004413780866187334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140753999134952) (lf 9002839868166017318962) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1677893651) (lf 15033172003) (lf 1677893651) (lf 1677893651)) (node (lf 516151) (lf 9298059838636526469184) (lf 516151) (lf 516151)) (node (lf 123709958095008) (lf 990866690986704904) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023615) (lf 115454627168316) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 1135039060579942512) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 1044909887320743944) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 9002956940865608237068) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 112160655638556) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512451469747699730) (lf 1099000916034355242) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990771) (lf 120952453562404) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 109955994902552) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 119859653066816) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817037) (lf 1099000918181838922) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 945853784188928050) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 9298077857433082495048) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 666609716570521612) (lf 1892581) (lf 1892581)) (node (lf 2105569) (lf 13154058308) (lf 2105569) (lf 2105569))) (node (node (lf 86441664369572614215221262) (lf 117657408552976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 1099000914021089292) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 97866467393556) (lf 7315742795) (lf 7315742795)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 11677319192) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 105015306240036) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 108861583835156) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 900799099506311300) (lf 3539313) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433745) (lf 8043681221830785957916) (lf 1433745) (lf 1433745)) (node (lf 120960373522580) (lf 12819300408) (lf 120960373522580) (lf 120960373522580)) (node (lf 1675407238955417700) (lf 14764703780) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1224988445433233416) (lf 927831143905607708) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 131955220676686) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1062972121699680338) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 127555697705016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107144219) (lf 918844288233209928) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 8855446081551400173658) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 9395732492) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 1044943972181147718) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 1135009369000722456) (lf 352291) (lf 352291)) (node (lf 121509793849485) (lf 12818513956) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 990873288056700948) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 9298167905236374257692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553853078) (lf 1004411581708681284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 129753513033766) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738222026781) (lf 7379562422871689527354) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 891787497707962376) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 1098987168514752572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 1008919579315667022) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 882810539452432392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798631) (lf 111060070252556) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 127558113624156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 1135019264605519896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 122606687289382) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 101159096746020) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246859) (lf 981874338628845584) (lf 10537246859) (lf 10537246859)) (node (lf 4094107669) (lf 131953610063926) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139083) (lf 122608834773062) (lf 138003542139083) (lf 138003542139083)) (node (lf 140753999036600) (lf 990889780730888242) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10537312389) (lf 16107462768) (lf 10537312389) (lf 10537312389)) (node (lf 1564855) (lf 9298077853035035983936) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 134148203937852) (lf 2105473) (lf 2105473))) (node (node (lf 720662262378037388) (lf 1008885487810838544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 110514274869385) (lf 1004393985764278284) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 8707908114877520871436) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 1941675) (lf 123155772080156) (lf 1941675) (lf 1941675)) (node (lf 14430134419) (lf 882810542271004722) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 13153894436) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 113262784528408) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 778328) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 882806686598266936) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346069) (lf 1008913531397734458) (lf 48929945346069) (lf 48929945346069)) (node (lf 1614019) (lf 8265123239698251857992) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 891789696731217932) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 134153572876356) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 1004400583371014164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 828743699323617300) (lf 7181262891) (lf 7181262891)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 4362346513) (lf 13422362648) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 12818284580) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980484331) (lf 7748542319452104507412) (lf 16980484331) (lf 16980484331))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 1974465) (lf 8043699236229295472668) (lf 1974465) (lf 1974465)) (node (lf 134155184144532) (lf 107764957872188) (lf 134155184144532) (lf 134155184144532)) (node (lf 16980549861) (lf 1098993765584617508) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 1008913529384468508) (lf 9731956877) (lf 9731956877)) (node (lf 67623924883483) (lf 138552827412566) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218701) (lf 127550328922200) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975724) (lf 1062950674377670712) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361547) (lf 1008916280780783688) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 122604673818632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 1098955282677465100) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 129755928952906) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 1008911876090232856) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 127550328922148) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 11140382756) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 1335363) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 105564793733166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106505241) (lf 14966882372) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577650871) (lf 11408998442) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 8265006138411358617658) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 93467615510536) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 990902974870536252) (lf 2105567) (lf 2105567))) (node (node (lf 85835946946058649289785356) (lf 1080981571400237142) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 12818907144) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8707773006888699510796) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 134155988795496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 1135026961187029016) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 1099000915765919782) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200706664) (lf 101160975794212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537279629) (lf 107212852920344) (lf 10537279629) (lf 10537279629)) (node (lf 7852204053) (lf 112162668904506) (lf 7852204053) (lf 7852204053)) (node (lf 120410684874907) (lf 1098987173548294214) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 882803389405626418) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 878307492130979886) (lf 1677910023) (lf 1677910023)) (node (lf 11806492703664705601592) (lf 9298122889031309770816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 120955406614536) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 891820484265033796) (lf 8657969249) (lf 8657969249))) (node (node (lf 990878240020267148) (lf 8264843985735028801552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 110514207752328) (lf 1004411577950584844) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789404873) (lf 945837291111481364) (lf 132506789404873) (lf 132506789404873)) (lf 3309863))) (node (node (node (lf 13745036271621) (lf 3228009) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1004413779524010034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1062957271447273508) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 123156241842200) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 15570821224) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 945857082320977976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 918839888039215168) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 8265105227498765598796) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1062926485121433612) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1062957271447437380) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 7527172381168909221904) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 1004411578487455764) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 828743701202665492) (lf 16040943819) (lf 16040943819)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 864776894657298456) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 81370236518420) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 9932603412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205143286557491204) (lf 3309933) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 7379562406379015110684) (lf 11745452199) (lf 11745452199)) (node (lf 14161584277) (lf 1004423675128807474) (lf 14161584277) (lf 14161584277)) (node (lf 16577880243) (lf 108857557303332) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 119860458373196) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 16375513183) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 107764488110136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 981891934036115520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953940561512599404548) (lf 8855446073854818779212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 9002812825677532119052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 9002920943954426413126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 15033171992) (lf 15100813469) (lf 15100813469)) (node (lf 59928551661581) (lf 122608834625572) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 9932832788) (lf 16175177933) (lf 16175177933))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 3959873587) (lf 8265069172313467502620) (lf 3959873587) (lf 3959873587)) (node (lf 65426915254295) (lf 778300) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 101166210285606) (lf 7986798679) (lf 7986798679))) (node (node (lf 720655664502898824) (lf 11678277678) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109979) (lf 138553498501216) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 630578718649188360) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 945863679390810172) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 981896882039767116) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 105012487553032) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 882782498684698636) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 1098989367538155594) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 963880277192015896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 1004403883113906214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 97860561813540) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797105876965343236) (lf 837759150552727568) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094058533) (lf 123156980039726) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 1044942878508122180) (lf 1794139) (lf 1794139)) (node (lf 17248985273) (lf 828760191998033970) (lf 17248985273) (lf 17248985273))) (node (node (lf 14161436819) (lf 14362632278) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126696767516) (lf 7527172407557188288576) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 12987084341976450695200) (lf 828737104132898824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 15570108476) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 1080987066810892384) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 74773166751752) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 129751768203276) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 102265050841116) (lf 15772016811) (lf 15772016811)) (node (lf 63228026216531) (lf 11409285162) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 111055640952868) (lf 17248952557) (lf 17248952557))) (node (node (lf 13758472325) (lf 107214061027352) (lf 13758472325) (lf 13758472325)) (node (lf 11363716799950965997588) (lf 112163071557696) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9224371956933029609626) (lf 122609103208522) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 11946098738) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 8043699260418551283784) (lf 17248559289) (lf 17248559289)) (node (lf 876579) (lf 7305577262904345001996) (lf 876579) (lf 876579)) (node (lf 17249050849) (lf 8117477227315245695044) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 109960827043856) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 122604942458892) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 93468420816916) (lf 16175145161) (lf 16175145161)) (lf 3309867)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 1008892084880637976) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 1099000914557960212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 107762072190996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 16443482261) (lf 122607895019576) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 1044946171204288548) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 878307490923020316) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 117661569302606) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 1004423677276291154) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 115461069619256) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378259) (lf 1135012670153392192) (lf 1946378259) (lf 1946378259)) (node (lf 13758931077) (lf 8265123247394833252438) (lf 13758931077) (lf 13758931077)) (node (lf 7047258149) (lf 882782497342455820) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 129755660517446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 864793387331960856) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 1826852) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 134150351650836) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 8855419025868775440412) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951430) (lf 134153237332028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 111061815083046) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998013082) (lf 7527109351664846848054) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 81372987424776) (lf 794719) (lf 794719)) (node (lf 1007679) (lf 1098986069003108412) (lf 1007679) (lf 1007679))) (node (node (lf 1286173) (lf 1135019267223158860) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1004400582565707784) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 108861046964236) (lf 7047274535) (lf 7047274535)) (node (lf 3391763) (lf 15570108504) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 963882476215304216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339946054) (lf 12819152934) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 945853783786012708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 918823943845543952) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852154917) (lf 109963377180726) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825608357357895706) (lf 13288333382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153056760913526968) (lf 882803388063383602) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1946361877) (lf 15033720928) (lf 1946361877) (lf 1946361877)) (node (lf 516143) (lf 8043699256020504772672) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 7305793433487435923464) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 1098993765584617532) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 702640708586242064) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 1099000913752653832) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 990868890010189836) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668770955282) (lf 860288695843356722) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986913395) (lf 129749620326436) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 109964249595928) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 123158187999296) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 14093639762) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 9002956961756329164850) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 8043744296414825070664) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 8559955859918876213260) (lf 1925349) (lf 1925349)) (node (lf 2105537) (lf 120959433146436) (lf 2105537) (lf 2105537))) (node (node (lf 1319067) (lf 119856431841296) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 105013292859412) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 7748434233061047418900) (lf 7315742763) (lf 7315742763)) (lf 3506479)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 12214255640) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 122607492284452) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 891794095985967124) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 109960357789828) (lf 3178869) (lf 109960357789828) (lf 109960357789828)) (node (lf 1974447) (lf 8265042150715703230492) (lf 1974447) (lf 1974447)) (node (lf 134155184259220) (lf 14966784056) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549875) (lf 15570108452) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971784716) (lf 963877533110681628) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064487979) (lf 138552290541646) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305037) (lf 1098993765584617535) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653533) (lf 129754720993336) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959644179) (lf 927851487487967304) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 9298167939321234718810) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 945832893065166860) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 13556711498) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 900825483422728216) (lf 417827) (lf 417827)) (node (lf 130305886871693) (lf 14965997604) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 1098959680724205588) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322978) (lf 9298239962830412316700) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 1004413780731969604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 134151559610406) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 7527136375461634375738) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 9127100424) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 13556596796) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 882780300131205128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 7748542315054057996300) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 129757136912476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 981902372551442456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 1004423674323501094) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 891813885987192868) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112710479093899) (lf 1008895936393117712) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852236857) (lf 138550679928886) (lf 7852236857) (lf 7852236857)) (node (lf 121510733373595) (lf 1004423676470984774) (lf 121510733373595) (lf 121510733373595)) (node (lf 140753864818872) (lf 1062947375842558002) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 85771907383428) (lf 16912449571) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 8855365002464456196160) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 108860778528776) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1062970465587003452) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 85771570872336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595147913) (lf 1004400582834143244) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551800392) (lf 81367887282196) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3162407))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906201741) (lf 131951865233436) (lf 15906201741) (lf 15906201741)) (node (lf 16309248211) (lf 1004410480989077554) (lf 16309248211) (lf 16309248211)) (node (lf 8255332435) (lf 945863679390810148) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723147) (lf 117658683621400) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 113263120072776) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1826904) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 891813885987225656) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945346057) (lf 1080966176089964602) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630403) (lf 9298140907827865796680) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9395535884) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8707809066472044118084) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 7084387473004291375120) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1004403881905946644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 7305739396888977145876) (lf 16040960235) (lf 16040960235)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 6509830161) (lf 13690830872) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 14965768228) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726093) (lf 909808494495481876) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 1974417) (lf 8265060165114212745244) (lf 1974417) (lf 1974417)) (node (lf 48934106587207) (lf 122608700391484) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072821) (lf 1062977062656868388) (lf 2072821) (lf 2072821))) (node (node (lf 9731956873) (lf 1080953531236483100) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 123159932829786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890863261) (lf 129757338239064) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606975708) (lf 1098979471933505592) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 122609640030271) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 7305793435686459179020) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 134153975529546) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 1080969471201902616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970472097464516) (lf 129749620613156) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 93462515236900) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 123158389325859) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094107699) (lf 109962840309806) (lf 4094107699) (lf 4094107699)) (node (lf 53332287234073) (lf 1004418178778546244) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577896681) (lf 107763548586026) (lf 16577896681) (lf 16577896681))) (node (node (lf 12013723795) (lf 13690830883) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 8855301948771138011194) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 97865662087176) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1098989367538040892) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 1135024766928781398) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964805) (lf 9127583752) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 115458116829196) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 134156257230956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 1135030259721961496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 1004400584847409194) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 990893079265738788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112710479126669) (lf 286744) (lf 112710479126669) (lf 112710479126669)) (node (lf 4093943829) (lf 123157785346106) (lf 4093943829) (lf 4093943829)) (node (lf 138003407855771) (lf 1099000917913403462) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 9002893911361545863218) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 900827139535339566) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 8855446067257749012544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 127552476479496) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 8707755023276515573828) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489035404) (lf 9297861653864642740240) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1044945627757707400) (lf 1004413776973873164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 81369766330388) (lf 15638257865) (lf 15638257865)) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 7527109337371195686940) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787653) (lf 12819251250) (lf 14832787653) (lf 14832787653)) (node (lf 16846332147) (lf 1098986069003108388) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 123158389325848) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 15570108511) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366077) (lf 101160975827000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846101) (lf 918841539252813888) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940561512800755778) (lf 9298122895628379537484) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990891) (lf 1098955282677268492) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 8707854102468317904964) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 8265123208911926280208) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 12819005460) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943787) (lf 8117396136133673811988) (lf 16040943787) (lf 16040943787)) (lf 3277117))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 548869) (lf 548869)) (node (lf 1826959) (lf 900805692213133336) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 122605479329812) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 945837291111677972) (lf 1941613) (lf 1941613))) (node (node (lf 9740205143287027277830) (lf 3342701) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452175) (lf 7527136358968959959068) (lf 11745452175) (lf 11745452175)) (node (lf 16443400341) (lf 1044940128856637490) (lf 16443400341) (lf 16443400341)) (node (lf 16846315731) (lf 1098987168514752548) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 10469531676) (lf 13892706439) (lf 13892706439)) (node (lf 4362543159) (lf 123158993305676) (lf 4362543159) (lf 4362543159)) (node (lf 123709890977949) (lf 16376389748) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 882806687940509752) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 1008911880586788928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 13758963909) (lf 9298167931624653324364) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 828739301277106188) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 13288276038) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 16107044888) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468941) (lf 122609103093796) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484325) (lf 120956211920916) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 7717969971) (lf 8043744272225569259548) (lf 7717969971) (lf 7717969971)) (node (lf 47834326425623) (lf 122609640030268) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 11140562982) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 138554572243056) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053652125) (lf 7231754255613330292744) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056879) (lf 107758045659196) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 1008918477656555596) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 74773166325768) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 8707854105766852788298) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3342675) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 981894675969933336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097415308) (lf 122606687060006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911055) (lf 882803388063301668) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461066) (lf 864780748316999696) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4094058517) (lf 131953073193006) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 1062972120760156228) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443580601) (lf 101167015591986) (lf 16443580601) (lf 16443580601))) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 7896107289032050409536) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 8117396129536604045320) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 15838576700) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 1080987068958376032) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 122604674023432) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 105563585773596) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 1004418177033715754) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952553) (lf 491556) (lf 17248952553) (lf 17248952553))) (node (node (lf 13758603405) (lf 107214866432024) (lf 13758603405) (lf 13758603405)) (node (lf 1499191) (lf 113262583201856) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1004423676739420234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 127555295051826) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 878307492936286266) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 8265060189303468556360) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942115) (lf 81373255860236) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 8707773037675025088580) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 112159850332176) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 1004423672578670604) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080992019110461640) (lf 801722101559345172) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 2214830097) (lf 1080949679992307736) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 122606686879780) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314408036) (lf 882786896731209748) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 7527172387765978988572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 891817741928415288) (lf 16443285653) (lf 16443285653)) (node (lf 8389566579) (lf 14093533220) (lf 8389566579) (lf 8389566579))) (node (node (lf 9346855575561) (lf 900827138327379996) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526455) (lf 119860592590926) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766861) (lf 1044950569250971730) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067245789) (lf 12348751928) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946378251) (lf 1135014321366990912) (lf 1946378251) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 9298140915524447191126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 891789696731414540) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 134153707094086) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 981886979388424216) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 115461539381284) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 945837291514511380) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 999917328870719638) (lf 134155384815676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023639) (lf 11140792358) (lf 2023639) (lf 2023639))) (node (node (lf 5570256915) (lf 12885426211) (lf 5570256915) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 7896107283534492270646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 828737101985251336) (lf 778331) (lf 778331)) (node (lf 974959) (lf 909835981346619452) (lf 974959) (lf 974959))) (node (node (lf 33537051025421) (lf 1135019269370642508) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393151111) (lf 105012487749640) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927751) (lf 8707754992490189996044) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 15838576728) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 981896874993221656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339945998) (lf 14966636582) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 97862440861732) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 927831143100301328) (lf 9731940491) (lf 9731940491)) (node (lf 7852154901) (lf 112162400469046) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439179) (lf 14966898758) (lf 121510733439179) (lf 121510733439179)) (node (lf 140753999134904) (lf 11945869362) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10182728842672787832836) (lf 15033172035) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581247) (lf 8265060184905422045248) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 107761266884616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 120952453791804) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 9663873040) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745161) (lf 1004384090159480844) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551800420) (lf 1062926485121859596) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 105015306321970) (lf 14698602707) (lf 14698602707)) (node (lf 7852679251) (lf 134148203708452) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 112161125400600) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 14966997074) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 990889780731117618) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 981886984287633466) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 8265105225299742343240) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 801717702841630732) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 127556503011396) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 123154966773776) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 122605478903828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960523) (lf 801722103438393364) (lf 7449960523) (lf 7449960523)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 12482723864) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 105015708942372) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 9002902902068126203924) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 109960827576454) (lf 3228021) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174669969) (lf 9298059818845317169180) (lf 16174669969) (lf 16174669969)) (node (lf 134154513055892) (lf 105015709204536) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007283) (lf 15838576676) (lf 2007283) (lf 2007283))) (node (node (lf 1224996691971784712) (lf 981874339434151964) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 32439015923739) (lf 123159664394326) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980386013) (lf 1099000918718709842) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 134152767569976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9298239996915272777818) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 76971720015884) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 120959835799626) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 918839882200645656) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 122610311200804) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 828753594659684388) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 100067235512366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348809) (lf 13154902084) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 801734196187250730) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 13422362659) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 7600923351756606799930) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 74772696563720) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 945866977925742652) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 1008923975214694486) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 1004410478170505224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 909804096448970764) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 134155183489116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3178845) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 1135024762163740696) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 1044926379995160614) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200723052) (lf 12348489764) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13758472331) (lf 1008913528579162128) (lf 13758472331) (lf 13758472331)) (node (lf 3825508373) (lf 105565599039546) (lf 3825508373) (lf 3825508373)) (node (lf 138003542139035) (lf 1044943978019749958) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 1098976173398392882) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 8265105220901695832128) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 111059801817096) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 7453376426261984362564) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 7526974222785304559632) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595131529) (lf 122604942229516) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551784008) (lf 891794094777729044) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 1941645) (lf 138548935098396) (lf 1941645) (lf 1941645)) (node (lf 14698569875) (lf 891817741525762098) (lf 14698569875) (lf 14698569875)) (node (lf 8255332403) (lf 107758045659172) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 117660831105048) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057741) (lf 14764728412) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 909828284765143096) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 1135009371618508858) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 9298167929425630068808) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 945832893064970252) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9002956971651933814852) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 8265006115321614434320) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 105013293056020) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 101165002326036) (lf 16846266603) (lf 16846266603)) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 6510092321) (lf 13825064984) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 107764957872164) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177957) (lf 8560199058696801173524) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885787659) (lf 3277175) (lf 2885787659) (lf 2885787659)) (node (lf 16174817425) (lf 8855355975473992138780) (lf 16174817425) (lf 16174817425)) (node (lf 65426915254355) (lf 108856349286460) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007269) (lf 801731997163995174) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 131956025983066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 134155384815704) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606910172) (lf 891820483057057852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 1135017070347386952) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 14965997631) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 7453367388276404027404) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 8707809069770579001418) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1135012667535654936) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 129757338239012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 909820588183601188) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559941) (lf 107212047581200) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825623077) (lf 112161863598126) (lf 3825623077) (lf 3825623077)) (node (lf 1549291054346977352) (lf 107758515585092) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577896633) (lf 111062083518506) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 9298023806540972556346) (lf 8389140541) (lf 8389140541)) (node (lf 70925010313305) (lf 828737102253850632) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056439) (lf 14093533244) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 1008926174237950042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 14966390792) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 9395961868) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1098993765584666706) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 1135039055815114776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 1004410480452206634) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194349) (lf 1098979471933243428) (lf 16175194349) (lf 16175194349))) (node (node (lf 13758505101) (lf 1335320) (lf 13758505101) (lf 13758505101)) (node (lf 7852236837) (lf 131953878499386) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029675210) (lf 13556768842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 9002902918560800620594) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 963877534318641198) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 9298167925027583557696) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843843) (lf 129751499767816) (lf 843843) (lf 843843)) (node (lf 8657838145) (lf 111063828348996) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 95667175669776) (lf 270363) (lf 270363)) (node (lf 1044945627757707400) (lf 9396019212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 990873288056274964) (lf 16175145189) (lf 16175145189)) (lf 3162411))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 8264979100320919928860) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482323) (lf 11946156082) (lf 16443482323) (lf 16443482323)) (node (lf 16443662547) (lf 909835981346619428) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 131954482479128) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839366271999406604316) (lf 15571083368) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329235005) (lf 990893079265771576) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 927848738507571264) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953832472922519257092) (lf 8265123241897275113548) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925315) (lf 747674507984289804) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 8707908145663846449220) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 9932890132) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 882786895388966932) (lf 16846250187) (lf 16846250187)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc645087f0a17706740e9489b902e226a85cc06700e60f7a85bc0730b8e0ee285ac105020200ba1c1c36b070542ce296875f0a85153628b854c9cbf069472f50b1a14a19a2857cae314360c2c56650ad84220ccc855c191037d42a6109886b037e1ef640687bca133087c84c50a78dd20ca22a3c52d0a8d429631e863b0b09428e06d81daa143019c84fc049011d42761bc8373092d426e29c86b7074e12ca84cc52d0ebe150c815835e86570d44195509780ce023a3f3c7ff0fcd425600d8023011d424e00f808ea123019c129508f8b8a17043a843678ece0d9a846c085211721f43cac85d0f293f8e180816901293e4e11b85bd049d21d632c87e99fc61fa2339c0f1050516ce2d9867305da15a4122878910e90cb61a8832c9ef30d44374832c9eb706740ec4dd18b16174a3d3c7a7144936e632486450b09130e24e84c29b5308cc04f825e8aa31dbc2a84da79b4e3de41e38f5a9b4f0f341e08f929b3f367c6d48da7082e37426d4cd9f1b7210546d44dbb879a162c1c14db98836367e6dd8db90842367a844c73f170b1cd43694b8197022e242768b84a10f1d54383478586de17cc3c290829efb107420c8f7ca10b00fc1c250838466029412f43858b220e1240bc85d102d1ebe3ff87ae9a5710842118d2aa10315d42bb86f48f1b171c3c648718b3616f482547458e8a1d0439f8249060607fc147424b8e8a1d04125828e8fc70d3c3b9822906cd1e9e1488a130532273c14d8a27069e238446e852d0eb608740b085450f4e06740d48a0309de288a3d3c52d0532273c10e829b144e1d6c46e88e1069e0a4450981610a8a1e9c274832d04e209cc3ec8a2909f6280c11181d88fb31d9c38f47a78dd21bcc51484ed1445058610e875b0a5a18dc1a680f10626217c43288b3111e1efc3f488b10f4e223483f8283022a045c32b865904ae16b402d809f006617b42c3825f0fca1f8c42e889d0f0621c43ec80110ad209140b086a303d61ccc0c586d7065941fe31b834d01e20a0283ec75906b941ee296875b0a891c8e07380db01a61c8c035802ea01f163c8075079a0961d843a8507786ea14ec29c83b8a0e71dcc83950758d821b243a850738a6a08a42a8507181fe0492837d06d1ee216547de506d8b1e16447b9506b8b0a1a5431650699eda16547db5067828a11ea177c34b05dd419636a8810a0530d1c814506380720e02830c37500da04241dc4251846e01cc1468250a0bf0bcc3c6505d9ed610946df505b815a102a82cc19f0336102a82bc80120ab22cc3f4420583e60814092505390c2414645587b6a09f1d6c296863508a21964826cfe31065412e37286e30b0941262fd864ca08f08dc128478d846e1e32822d0451ee240e47af5045a08a106420b8dc4a08b3e6c2128db2a087353c6af84171aad41061a78366a07f079408a503d8dce144c38f503b8326133281cc41f082e368222ec53b0212117281bc0ad081d40d6375847509c540ce6a78d5f084a34a2818d0311ee2108c6e250318842109c6d0502f9b823ed42128f6ca05b14b410f90290a8a40ae404886790d2219a814c21f06c1409e1a886f10c761d42812c5350a321532811c53706a21bcc3a8502180a20e3a80fc5dd0d95407634e871c83bb1a2c0a282b683b7076c0f681dc90ff15a443f8614a03716d4030839ca03302cc2bd85790aea09bc0d0802ea02f08f43c8c0830f961b5645287908da31b5439b86d0a02b220c3e650138df6109c30a50118eee203a1bec36b06f9403e37e861490ff21fc451886ca01b17ac308500b86d60e12804c5ed0c21401e37e8612a00b0e0430a90039026220e44e8882a0031aec0b682fe904b209445187c89fff1a2437982b89ffb1aec0b684b09ff7084c0f585430f7e22cc42f4ff983d6214c45587c09fef209445187989feb1af436187509fe7013c1c74ff1836a109c06540998dce138a04bc0990026025a7f5c5350aa1185e1bb8fea8c27185c2aa86129fdf3f0c0aa4fed8bd6106c30a4feb8c0602dc2064fe98de20ca27f3c5850c9a19f43a84fe58ab617427e1c137026a082222ec64b08b91c8e0e281cb01a6082409a8fc28e431c8439a87229f8708dc074802f038a072c7e14fc984763f223eec53b08b91e263c487dc9fc722cc445481b914620923bbc777103538fe2f685eb1c7d1f7e45187de908b207441347818f02211243cc5d30ef71dec43c4fe1806600e46d0481d8ef620727efc829113a210a3c2c3f10f0a1f92416c7550cb11f5e45287d68f0b1e1441647d591461f527eec89d0fc53f6e2d685d2800f001c002846a9fb304647ebc8651fab223c3d34fd382ce05ac0174fd182d205940174fcf81e2045a3c6c07304a50d7e1a3835e8f1718dc3ad852f01e208742a2885f10ca1e343c588510f4e22342668115083e195a143c0af050e09ba7e6c139056d3f2e2108d5a9f9304e434082b69f8f07bc0fb81d89f8b066c0cf840e9d9706740cd8eca9ca307c40fc81d8847b08bc11e42c39ca20b0c78142bd9f8a3f1c15e82d11c953f1e76782bf1ccd0b0e1618e6f057e3b5a72fc73d0e6a099c1964e519cbe0b5415e82d11ca10b0e16182d91c893c0e72f8f029d9704e401785830571397e72f82c905be390a72fce5f058a3b2a781ce531d8a0b347814fc59d8e395c1628ef89f8701bc104437f86d60dfa7e0c21f06b9) (ReplayFast.packedGroup 6 0xf9422751478eba451a8b3c1e5229545963e98818a2c701f425e811922c33f5c2a3515f8dc20f9c266515d9fa20c028adc0f908a144ee108913aa2b31bcc27351578c3e16128aac0d9019e00ba8a9c3e521ef18d487b515181e611441e38658a29f03c48a5514d809a03a28a5c35f21fe04528a4c637228f44248a2c8930cad4456306875509fa064c36d83e70e12445426651438e121ef63de88aea283065c370831ea27f070489ec7b9022944ee27d90caa2730e1c2485137832e133289ac387088144ce0339046a263434c2a2503fa07e0702897c5bd208d44b63ac835e8a37146c2a4451f844a147c2a7512b833e1392894c635089d449e2e383b6a24b1474891c2250a9544860fc8124a23f145488ec2270a95446e0c984f50db6133288cc4e90a95445e11285190a9544563ff88aca2270fdc2725111a02a185287dc21321f5443e1fb845ca21b0fdc885c1a90de6139232dc5150a91195632d87270ca9442610891078eba0d7a882c2271fd5440e1c38446a20303cc1af811721ff1ea440450fd8ebe0d7a87dd0c920a6070287cc8670fd9432e3af90caa1ef03cc22750f59faa045a879c8890cb143c60e090530a89224e4058892a1df13a42a450ed844e153a875c2270a9943a687185468f671ecc40450e7899a107c08c50e58a8a438e4338890a1c30a6404b50df8b7a424286ed01f0cb11ee67ea87b8a1b71e0440a50d98db6132a86bc4191ce543562a190d38e1243464398860a19f4324866cfd7022d4216842835ca1970d7c842c80920fb219c2a2506b902e1f0a831c78710bd40ee0318065041140c63c187c29fb33f64864502f83d621b2816c1150cae407e3d58892a03b18fc22f5017803a023a809c4e90935401631f86689ff70e842594ff18db622327f1c0f3022d3f3e0b686bb1ffa11c4181814505711fee3fd886a9f83051434582b89efb1c1c2c7870882c30d440b04723809a1c8a765c5a120d536ee2968ffa916f0dac802478b89d61e2a45ac3531fc516ce11885b2916700dc80b48b180763fc2455c58f202522a61a3902c914b40c481748a384763b2a2a6c5350a99228620f8f7c913f1094842489d807236ea3c2c0a50f0919ce1a6867290e308dc4384899868e41f21c2c36b0709223e1b59062911b14bc81d48698d5a407a42ec76120390d861a3836085030d34140425b8466096a12fc23304bd0976119825c87eb0dbc1fa485584363f3a2a2c52d0a890e5e1b68396873b0db41ce42f186960bc2122c2310489090e118824285070d3414143f186de0fc2406c3471f810d761a3835c86b70d1c1ad4359868e0d621c0c36b070111ae1b8846a87330db41cc439b86da0e6a1cfc36d073d119e1b8846688d30dc423444c98a5e1322266c52f0999113e299844e8f5b20343d6480b901a202a3fdc80d0ff51fce40687f28f5720343d541eb90d207aa3ddc8690f7520ee434883a8fff21a442a47a990d21ea23d9c8690f6500463ff80108fa71ffc3e947a18ffe1e823cbc7ff0f2d1e0e42e87828f3f21743cf4889911e223241cc88f10711fae44787ea8fdf22843f7484991422122099c8ab026521ce45588a890a722ac4294831915620c23fbc8ab0fed1f1e45987c68f0f22cc3c3485191662142419c8b310651fd645987f48d532224354486f9112226242dc88910b5213e444884e8ffb22243fe4859913a2162414c89d10511e7644e879c909b229442647c591461f123bac8a30ee920fe451883e8e6722dc399486d916a1cca3e3c8b10e651aa644f86a88ad321bc2b447c590da15a23e1c8730ad107ae3e281ea8f7f1f0c0f547ad8f8e07aa3c3c7bf03d504ce3d6813280231e1c00847838f0600423bfc77f00211df63be80108ef31de400847758eea00423dbc2130a5a151443088ab0f6e06440df88a90dba1c1c42f88b30fea0b3c18ec34906390c7e1a4831e899714bc26544a98a6212a2226c53308991146299845087df0dbc1f743f386de0fca1f6c36f07d911b61b8846c8a8714b42a145418a5a1502859c21f2165429e1a890a6813314dc04c45518a6a15421b3c34f06cd424611b9090a0bf171c82f50c9843a41ea863c75f2051420e2f9908284970414125505986ee416282dc37720b5419e3459066a06f0ddc81b50c5844a40927ffc23b1ffd406e1b6901aa0430dcc8104ff386e63fca81ac53720693fa61a88fe8851f0d5414744618a7611821c7c373071d137e29b84de88230ddc208440b86ee102a204c37708113f3611d8fcc88b714ec22d44598a76116222fc53b08bd0bf61a982fc86030d4c180430386a60c0a197c351065d0ca61a88328864f0d441934253846e094a127c237049d095611b8254850f08e414342b384760aca15bc23b056d11ee1bc847a849b08dc12643b786ea0eda25ac539096912ce29c84b2896314e425842fb86a60bea17fc35305fd0aee11d82ba856b08ec15a42b984760ae2137c23904dd0ee61ba83b8876b0dd41da43b186ea0ec21d9c375076510361bb840c881f0ddc20744ad8a7212b2257c539095d139e29b84e689c714dc27144e18a6e1382272c53709c93f161bb8fc48a9714d42a545498a6a15222a7c5350a9d42de1ba90b69ffb14e47fe41dd84760772800c3532001430e024909302a943060c290bf90c61ec645087b084a3171c12847c18f8207aa85ec0430705)) (q (ReplayFast.packedGroup 6 0xd441a98c7724be336a8dbc09f01892ece8fe8bb2965b0efc8db42a986a20d4c15482a716594a6602291b7a36e08f294bc5ab078e00dc8c95295806e41f2949c603016e09ba8c9d19304794a0e626928306aa0d4c2b5824ea3cb47942e95291a4fe3132946c57508194a0e6269283071e47f4946528f8f022082946d28106a60d547c983e0a51714cc07c81eaa5130214943c6d50f9608f2942c7d104794a0e1a9835500260932940c35306aa171c0398254a4ff0d4c1aa8f92a4fb1794365522581424894064527b803a03a293cc17f010949de05087d10f3e032293ac5ab072d49ce03483b6a4e302942f983f2a4df0284064526d828a1a2c15d526b8bf218b2934c3d724cf012c1c752659106183a931d2590189498621d838ea4bf1a0415a525d813e032292dc5ed1b5149663ce87cca4af0f2c1c152558e7a1d2c3695253877e16ac6e85251808a450a927c5bb076d493633c813108d5492e1a9834f0621492639e874b0d9547f61a9835523ef019c12651b38c6e195a8ccc3490dba1f1a8b2c1f103f247f28a5c339067e2cca876c75d0436452a873c04506fa41f68b2823c8d0b1a243424d518dba1c2259fcdf71e2e0b8c72b4b398b4a3fca4fac76f21d9044608889f514f12cde83e886c965303e48cc49f58d3a0d0c59f4111891a1224274868d0a321494286852316762cfc59c8b350eae1b6c594820b0442073c51689f52466217c430886510a221cc7ea87030c1a2cf40888077023201dc59a89f51672107c26681e5022d044659a8b3902221094303905d206605ec7064b298a4a2cfc2868b390db6146459d87570a462cd4246848909d21a34516821923ee27d4919885f10c2219442888731faa1c0c3068b3d1652044405d841f03a6062c266411182222ccc2f283e28223086425e807d1aa2044420b81e509992ca64fa84e900ee439c05d811103ca03cc07884cd166e46cc59451f78db61d5c06d81d3031648cc42f886110a221cc26690390e05439e03b81d30316439a8c2c4ed0db61d5c1099185068647da923c0dd04420762922c3c91ba1490e02d8039010a41941bf524183521bcc271523f8ec21a74367523d8ed61b3a91dc21900fa062291cc0fb01fa00ba91bd0ff06c146a60c886dd063908a611491a8a46b18ac38f52338eae13b42a243ab875617741ec523189d60f9c7cb522f8ed63faa916c75f245546e610e91b8a45708742a3522989f607028b6c4fd1f4d450e2cc8382a1a343443854fa78676450a7d1c47f09cd35ae0db81b91ad512d60b684b49ef708648b64a1189da28427b2c6db2261050e6cf88a11eca10947d3413f828604fc1044dcf9f46373c20c8f7a955f13dc27c84eb155d489e23784aca44b13d41f95223842e0cfc3ac830d06b948861a8819d0411487e0ce832ca43b067c1fe84e48333148c8b58199005d486e325810908bd226e44d8692a43347ec16147f7863e1fdc4015217a0ae0a0287ec21f21f948561078755018246d281fc20f0f521eec81f52138182083c8c292119fae0452907c261065946b68d6811482e7087429681170f463f543c3886502e6151a906c46f0961418e29684b902be418c2a35201a402068c159520b80b60912904c07d030d48060ee92010569481e0a6820d037d48161099184a4071b6c38451e9a3d206fa900c68909c502460248090907320e443251ff81ce3d6a0ccc19902a207528fec0e703a51fce0b187f2a3f704e415951f982da12ca8fbd0d10e0d1fce29883490d4e0a94399c2ef0fe61cca898c75722613b4e1528ed2a3e347c4237873f09c547d61bc837709c147ce0ce81d6a3e311bc27084b107fe3f4a8f7c85f0a8945d600f8154906f45d441b51ed8f5a20f23dcc1170f7206fa8f5c7bd03814436284910ca3d31eec3fc514383221b748a181c0a3cf016c2d690308f6f13ec3db51e58ef615a28f1c46f1ff947860ca831ca3bf03148eec7a11031476e12f805b0fcb1e0c3f251d9861245ba8ebc77b102147560ed8e5103b24754092517f844a45fa8eac049011646c28e9c6f104d20cb28e8c049207600ba8e7c049239b40ec04751cb844e1542889c6e7222547263b78548a38f0fdc2a5854903da1cd427251c58ffe064c36d81eb0942132a1d2c3a508b543ae3b290eaa387106479a48499092218a8e0c487013146fe4298860a04b08943b79024a37b0d7c0e091bb8f7620228dcc0f3022946de8b28382a36b1834816451f8eca147a8d9c3e508b946060c89180a36306640cd802ea3030cec8c051af833e07628d6cfd50f7d46ae4298834a3531dcc2a751a7833a3de28d2c19902a2075a0c4c547217e06223c5c1970dc21e2a8d1c7370e7e1c7a372c0e70c563d6c0ec871f03361b948d0c26f04f1467e3ac833522954676311903ca3370f9c8ccc639089d1a163428750a32f18e4140519584463d6a8c9c5d323231dec3e5518f9012219c2a3518d8dce141438f454d84521d942a6502d81e218dc816518b83220ccc0e0512d868244b28c4c0f10229461e3a3828ea30b13ec3ab8544a2770d0489d518384ae41fa8c0c6dd063d45fe3b7854ea2fb1d648bdc35f0e1245e64398802a2ef0e1c1f15175909212a28b9c07d022d1e6e06485d30ef61e6a8b8c21f219543a68748656a2df087403e84bd22db151c85f8186a2d7038c0a981d4a1a71d6c86990c8a2d3) (ReplayFast.packedGroup 6 0x14ec64890b718894b6e5d092a69a1b14e429d8d0ca5b314e429d91bc974330043f3827717414b5e17982b4a4c3168c0279260a5ab14dc29d80ad08214b4e29b853b085e416a7ecc3c3077e33025ecc21d1fb11ece18681850f660d725cbcb9715692e865d0848f17b11f9e3f38c2ca5a318242e64c538b5a16ac62952cd8df61a4a965c3c9248a475c1c04c598a7214ec2d685ab18b1348601281549813016c45947e78fce30246904b97972e13bc5cc4d21a572330e05d827898131f9c9508413007a33fc2c68c09103234846614c098a6e1f9c29d85f90822009404d80152542104c965803d0f4203240d68155181206e45fc4cc38a6e1f9c29d85f90822026c950842d259600f467f858d19864b34967c79f25094b36209803d019206e464e52a5827205523dcc20f0f711f9e95387e723db123460050838b5a016c1214da98b1a08f262cccd9216e3162690c381079233d2619c2df186534362d685ab19d3303c85b8c2499cf087c3af8361205642ca66bd1ed089d3356079821d22c2045a415c5390a7616b42d58c49216e32ca3bfc36f105604c43bf4c538a7214ec62990b719a532160248c6380ce025262ac5390a76316c85b8cdc986f14e429b92a498670b3463847e78fce4a9a417c5390a7616b42d58c55216e33523f3c7e7180120ae2638cd68fcf33fc2478487186630dc04f82330fce34646868ce719860dc42f9858b007e1064805880f10321f7c41f8c6318d23214098867908d600443e2849d00aa169c83b8cd48fcf33fc2478487186630dc67085f319d232f42638b2d105e20ac3f3878119ae31d46318c6899d317cc20e858b007e402c40787df10362cb46318c691902329c18a908298d31a04633c1390571318e1898da8986f1d0c0fe8c5f18c6319c634858b007e131c95e880f107e335c62e868102720cb415c4c33890e123c05d85350a7214dc139844519d230cc6608cbd196a330c26388a1259d30ce67f8c33186e0dac966889e98670dac44f8813110620643d0880f1036109401f8cff0b0e30cc9668c2699d302ec22285350a7214dc6748d211a3a344c6638419098e4b3e5bc8b7f0972293a966c03d0b1a41f2965c43125414b2603085b507351dfe3c0877ea58f057c10c84b90eae43042a152c580d241da961c5eb0836131c1f652c1a56a124295fc81506fd4af620c900aa57715f423d52b98a6e14ec95bc0b70c06104207bc681057103d607a80f70ee945e68bc8704a56b14e429b92a2a567011483e900a94b3108c8054a0b94164acc52c84fb14b54ace27784f514b9465e07c9196a56314e429b8b7909da2df2957c213255b2f9c2a2484d8982213440850298ebe40a407c8639242d4aae3ae8635043643ce5ee836097d31d6c8648be7a1c619623bec79d0ef92f76879880697a745e43834bcfa50e02225d0cbcf254e2fa45d0858b17a621f440b837d08264a845ee848d17cd4aa61ec8094a54f1cec3a486caa54b04ec23d4bcf979e2f5c16e8bd0a5470de483352a18a6e14ec94fc5f908112e8629c853b07760f341df8ba117b646f603483b297a7162c29c853b24a62f6c85b8bd30b5a174c1dd83cd076601a45d04bdd882a108c5ee470b8eae1c2a8b3c4fd0182083c3aa834122ce46f28bdc6f303520cb2893c7590db645ea508c073224d282e5058a1114194a763b486d2a537475c2e8512183da448294ac06104854a462de8cfa965b028420e8b2ca507158423652818b760ed293fc7690d9649263a38668a44b1b9c26f520b8bf210328fec6930c1a17328cfc603081d46468c8823ca1b7028420f80c487e302842f583f09b4f16ac1e3805d073533ee179825298df16b490547d78fae1de21f8c41f07e130a617982b697fb02d405b832c896b1aec25a4bf787620ee403483e297e330a45fe8bf1058a0b2c5fb4bf197e20b746374cdb842246f266bc1310cf211b2662c17b010932b6078821b233d2ff65fe8c2898e71f541214bfd989a2ff417182dd18e632b2658c017004a03a2655c3bb012d32861c18c87a1b611aa63ec53108d531ce1a8835324bd31361a8835323f52ece14e85e6915717b44554b2d898e0fca12acb2d189a095463e4bafa02a1842596cb2d175e2ecc21d874f0e7a4a443348355069e326a5d9cbb318e530ce7f685eb24492eee1aa834f05412ece5968c4d23fa08141aa834f0c4a0a825d7cbbb189a2ebc5d98c87189a4a0465885ab185216341e39192975f2eec6148c870b1a2ebc83e8c32975f30a462682c5175d2eee62691fd185200dc5dd4c9b81be0a82643d29119f530ce6148037165a104c619838098ef16ac2e84c73989a4a448fe874f0e7a0d541a782050cd20a8261cc355069e08141504c33a522313494083cd0782335a596cc4d24fe2cb2617c57d04dd308e01c838320ca020a60fc777101e0e0a609c79701092cb69418b2d182616342c58c1e982733142cc8c38965b4a0c5968c4c97db15d43164ba580ba0212596c255165a307c63982c519352cb69248b2d04aa304c5d28bed058e306a5d2cc332502308c8fe8ba500ba00e461c83bf0b56321c40784870eee30bc24e839c965b336c59682c518ed321e94083830796369a63bc045250232ac65083bf07064a545d7d1fd175d2cb612a928118ee321c0228b2c99b71a34924425586a20d4c1aa82b5056615dc00f825498ef))) (q (q (ReplayFast.packedGroup 6 0x8d611a877ea597162c965418984320622831c21920c5458e10a9162916f164445b4f6589da3d9291dc4bd247548a61099228a2931d748a4514f8436453a3dbc3390f6d37be2db8dee99d705046754be3843a2f8a96dc03d04794af601f92bc948b162c52252458b5a491252cc03f14b14a2e1a6928aa33703e48cd515f832e457a8b5c52322d5462610d9188a197087486552c58b324b128d4c33b23514b3628a854aa43b144490e512d842244b2889c50f2225227e1b5889e913b0dac44e480d8ebe203280ec0ff20394b160228380a55316ac2d68eaa92ef4aa4962897706662482962c33506822422954c965131a0cec485425d813e17b412e52878b2a495a942c4cf081d475611091d487f70fec081845aa3f31aec8fc52838b6e16e43a852698b3e49a2929c59f1fe5434e27d90d2a2a314348a851c784c245ea8c5c50722fd46162a2883908a1454623790bd833e138a833c1f703de0752727c5fb082137be2fa859b0b09377603682089a9b35346f782c51bb9353616e82c71c9d346611080fd0411342e6a68d0b1a320f1c7b74d0b9a16353a6a6d0671a163532833cd191eb13c861df8e809c2f385c16582e31dd1385e71682cd1bd5347668e82cd0596385a68ecde905c63b7a68cc3cd07823e2a685cd5d077e355203fd28700fd33ae0fe81fb19cb1a1415c48f78a7603fc10448f591ea23dc2c24cbb90b2210a650cca10842105c79d4ca19e52106c7904c878c6a03cc40488070f5220ec4449151022d31ae7138e9305c63eda62ac6430b092f9628191c697c703c490890c891531d7c4544bd581e618d42284bd1816a13542074bc98ec21b2a5e1c22320812e7e31a8be8973b084c0df4b9b8422462a5bccceb257231aa59bc5350a6e2dcc54984fb16e92a6617182cf182929161df90bc824f049c67a45cd898e107454d4127824e1734475c48919f1173641783c30b9a049c29a853903ea07f429b84e911d61274522848f03aa2a6459b8b7b09e62e3259bc5390a6e13e42778b78953314d429c853715322a9c2758aa8948b1274274853903ea07f459b8a45091e075259bc49d0a6a14e429b838716da13bc5b74a45870e2a42475c127090633ba2e6c127090620bc2448cf50b9a23ac6774a4389da294a475c489091e33e496985350a7207d40fe8537093a33842638b8d16f213e40eb8aa68b9b4b4c67c85cd0ceb33bc2638ce08b9b0f0c29c853719de12741c38b6c824f20bc1b6855f0a6e14ec2e58fd91976162c09387e718022e8424385cd0cea2f9461a8d1d1a16320c11780450cf223ac3e2880f0702104c20b905b19c923ae2f485eb25aa339233ac5cd0b96049c60084870fce32ec2c5882f1fb219d45ea8be317a219e4098849d008a328233ac127197619d46004811893a19e40988c868e5b127492646758b1620bc7ec8c4f06da19d4642925310fa205c396804507051cb644e8ba88ceb20bc62783910b9634341ef45cd824e30046278fc905e64b7a295c74925b9049e65d882f1fb2049c295907d256a162c0218383102a213c41784c319dd14ae61a82dd19510fae265872d0f0d04ae33f847a824f313c093882f072214e429b85cb025619fc23d801700ce4aa2095ccf5105e04ac24e8cee8257313c0938067105e05247ec84930a72172c62a8095008e04ac291814d152104ae29a81f503fa14dc34e81d30a51049e0a48127025613a424985390a6e0de483383eb094f320c1658c3487d714dc29c837920ce05ec5d682cb175104ae093812b08fe34640bd8bc88257049c41783910b960f7c65d8fd90b16010c1c188110ef6203c41f87770a6a14e467a817b178612740968b6f0432157c295817b097217345e18b9b072e11ac31a875b0ce219d459b4127905e0e442e583df19763f642c58043070620643cb87af101e313c39d85350a721d2429b853b148a291c5218a4911d64a0c8c283eb024e04b40958c810d0230a436943eb872a0db4295814f01ea1dd4109819307d62e745cf8bc71a16020425380bd23592e7629584a3093a2e747fc84c8a30b14d45248537148e14e4021838310321ebc346867f08f6049c0a7869d230a292a941c1490a7214dc27484ef0926053c33f812708f534360238d0ca0fb41f460a82dd18e141f616582c7183934360338ce9823e023a648c4c725062cb262ac39107b1314e0008382989714e429d8ce8988b00dc6d4482f905e333a5d5c52303a920be29c853b216e313a2afc5cb0b4e16b42d5855f17564b14625882f180234346228c91059a3154642848f07b131162d385ad0b56157c5d592c51a1a314c6228c5985a2328a629d2c525c920be2d685ab0abe2eac2d38c4b1a1a0b2c16b8c9125c63112415c47b092d157e2d685ab0abe324462983cf0aa6172c68682cb059a300496d8c5518b21234417848f10561084873455f8e761d242e586d30e761d242e586cb0abe1a0483e82dd1a1941f62d685ab0b4e14e429d907d18960bcc15b801f19f541f685b8c468abf16ac2d685530b96300496d8d0d006e41f462a92850abe205c44e848f105541f6686803718b230042a9855d0abe41f444e882b047a1f3c43792cd25c141f62a9907c992314e429d8c90a5cb312c971c06719f54b86245882ea5bf1d242e592dd8e761b4a648cc79216e310a5dcc04701292eae29c853b177242dc5d54c458a72) (ReplayFast.packedGroup 6 0x2529f9c5b70b3e179a9add35b1ff94fc69f68f5907863dba9f7c019004202529f6c3bd07923e2a9f5cdbf1f2a10647b54fad9d2236fc76093c51f594fa62db864ca7cf0e848fc53e583ee138a20ac4151b654f8e10c90e4a7c31704127489391264f0a5acc4b916b143963ad90e50cad4f669ec93c28ca31d6c3288544a7bf2b8c4548afaa7bb2874572830b159d4ee657288a9160d224e44993b8a7b7441c9ecc893277d40c6030903096072c0c25c8a1ca7af1c6c244871e9d3b16442c58e9c9eff16342c985991efd4f562e09046a7a73a5c20b8e88a7a316dc9e7c59b0bcd01fe02d807ea7970ccc9e552ad8eb64ab2761cec31a754ec66a48f45079a3c8a824c45320914e2611d93889d57017402d8eaaa6d34ec49b453cd8eb62f9a5eec75d17ba44229e5c19119b54da65029368a7931d1c2df933b26d923ee10b88faa78f064c2778b9ca78b16348db53c38eba0d829e0c59921cd4efe3ae8656a1c7438c32a518fa31e431a874c75b21d14ef60fb80b8a777087c3af8547205643f29dcc75d0ca54ede3ae86531126441a9dac1ef03fe04929d9c37506e60f6a9d8ca05042e084450653af81be11029c3c145092d4c3e130921ea3031b6c0c984f509951fee90287fb230143c6906852888ef068c23b4f6788323c2a6cfc5bf261d1d3627b8544815f1d3c3a685fd04de4e1c05782089143087487841439b3e050c450842708463d9a878c0c109f243c29d6c3e71b6509160308244a46b1d0439c852724692a3619b833915193bde7798f01082e3bda9d5c04701d14ea61a18b42838705340e153a785ba38b29d2c5f50c594e8e6f98ec50596394a9d0c21f0a8d4e7e3138584a73b21cc3815389a71200ba982d3051fd50e7e030839e945f1b6c36e8a2ea7370cfc19e89dca73307b42a75397875e01d29cac7410e721c6a9c9cfc11ff920ae284882aa17f1d1c85f8c54a7233dac7d784171f294e3e09d8490a71b006401380e8a4f7004c93d536f9ab24dbc787538b85c60b7c7025335807a4cd29c4c74f0e9a04f4986538781664dd29c2ce671d9e0b347a453839b2e3ce420c8f2694f70cd453d53818b7e0ee223bc47709cd4dfe3069130967b1a0415b4a8b81fe116a540ca81167a0cdc54540fd81fa01d29bec05d11654dee23984b09f0f35647c383c71f59281610f8213043228129bcd2a309294dde3a7874d1fdd4dd62fe826ea6e735647b583c11f0d4dc66ac8f6b079a3eb29b7c1791c494db62df83b0a6d728141a18a3ea6634ce49984a8386620cf419f8a82a6d328ec1068a88a6bb1a049ae4bcf8b262f3a0e1c33d269e46ec0e1536789fa13d45bf4a81867a0cc45404ab5867a0cfc55a53658bf610329b1c979067a243a054c0a9014e08229b0c013002a042a9afc06d07693a1e8718e86a6bb4cdc24b535b82da4cdc18153598a12137a81ac1a9206936ee27781931b7540d62849034a6af01940b7533d8a1a4cf25fbcbf707b14d5639c874724f94d4e41d8808a6a316dc2f3534f84220cf41ae534d8aee15f4326534b83de12c29a4c2ff05fa05a482345438eae053427d854288e311c425853478c421c629a2c38709354d0e1d084aca68301340aa533f8a46076a8ebc23704760bf22a1c20d0a86218c43087b120a2475c0c251e9a3520cec0c891e88f2300dc3c88c44a17f0e849974c558c8e31520c1d0bf03054cf623a90bca67712c4256816b07694ce61bc837509594cde11d83790d16161299ac59304794cce3458496a6633f4c259532f88e212b2996c4711ff94cae0858208a2bf3eb47b583bf1f0d20de8af86a7a356466a0b1c0f902c61a9a3dec6db03261c1c3de81be8d4f0e4c3538836a6533c4c78483bf1e0944ae289912a8efb1df40645053829a414a761cec3079a3af2993c16d0605414e1a19052a1a313ec902834321a14c9639c87470d9542a68548544a647086410a89eea643385c74c8dd9059e392a98fc06908b54c760f684e2906f20dc22848f7844223da406c4fb068220327bdc15d1ef51b5636a8778a10b1d7c842531b8eb6151a743c75b0a81347668e8e86a633141427253179a6a39cc1e68e94a62b011480553139f8605ba988c74f0e9a1d1c181832104112f3e01b8bcea61f0e84326530d828208221cfc5b5073d4c2e01b8c45078e01743c8530982da0c02639cc730f914c1e25e922aa4cb49943e652958b6a4a52982c1ef09654c0e16e8f48a6033c146a183c11e114bfe1e28f8aa5fb214c40151b7807a4b3c8db5203807a4b3c06351eb832647ac9014825904a0fca8ebc1e3037d414e27d920520a6070a3dbc7570f6d37466e891d706f94bee0008380a5f301bc1294e879d0e375c1678e48a5ef3f0418152f59436053453452f39d2239cc1e58d34a5e306a4197407380e6411a977c05b20c947660ae91d8a5db14242378490a5d711fc25652e9802a007404a52e5842e12f49724e7780ce01941814385a0060e12738c3bd1d0134c673b8e711a620ef46994e71878a0f2c73852e7883e113a860c21f25c939de69b8e7707823a12859d0c10a8d2036859902b10194b963af918f1019032e09f847a818f032c00180c6a0cb00e483252e387aa01a4940506581064194447465190ca222432852e19ce610946ba4235814208d296fc22103a54b7603483b48eff4a6c1c04723846e1c8a03fc03700fd)) (q (ReplayFast.packedGroup 6 0x1db4a5f4a2d947e0ce451654e182ce12c2a6fc77b293953762e186af077152d6a5a8dc2a3bf227c01f91dea9b70ee42ba8410a9b314a4267849688ef11dc29454d781420312a6ac375074e4cb42c254d3880a1f72a53c43124d5514638b947aa64f4ff404752d18c7e4e028fec6af09613b5e130828e8bb7176c1ec4e0b842613bc2a247afa90650e22b4c6bb264d159ea5390b68abb17fc269840e829f5144410413389a65052040c1330f81003e24e85ab06da19bc040800f00160e744108777103a21bc43b856925a21a4a040c66f0b56163c24e846b108220fc3bd889523f900460bd812d06e200ec02e83c5093a382c2b3855d073a208c3d787970022053c05e80809c1705ec096803b00ba127423588470f5e1e5c0a780c10101379e16682df05c6379a6f8cdf105960b7476b4df19c160b146f84113a1fe044aa68c20f018240b243ac63710ea41faa67c333221153360c8833b038147ae27a91ea94f32a0c5468a78a997039c0ec54c9886e49a28b4c809107618d4079916901e6202440387a911120454a1e80bb0c0e110a942c56f0c59078624d9285092d046614590468227044c0f08118a98f0d2c0ae87aca98b1d640c984f519b5530e07990eca37f15148df84cc8fef0ccc88481910fed308e02d858b079a308a871d0e3219151e63b69478a983067c289903d04ee0762a5fc30f297b1ac43694547897a151aa5dc63717cf1d6c5f3922aa97315d42be82b9269152dea5b8dc691e325f44bd802e91df23c4477802ea1af435c74454b79ee610947de54b59ede10947dc53138bf2103a8eed31304113d9e6c48f671e09030e8ee80c2a96708e413c54b1887e50bc22354af884a3a5aa56cfaf1f2a107c6df54ab8b0215cc31654a98afe15c4316542d847250b2a53cffd0f1952968fc807326114c361a98165261a528e35882fe8faf46c40e942438fae090aa50c03b03660322a4fc593175e4cd2a4ec5ad0ba1274e10b821b13a5058e31c8162a93717b430a5499a3ba0dfaa4bc233013e1dd2818c2312061525629c853b07a20ec2a49cc37092152468ef888ea91f19bc236548d8b4649aaa45c42f009e03a2873c5990796439a94bc58d252d31ce639823c89af137426b8492a913289c0a68a74a05748ac81593c2a90f03c48d654858d5e12b2a41c69f0d2e1612a40c3550c921d42a3fc22101b607621d8c5bb076114162a581ed0906138c39a85488133141404c546f834e51baa2cc04728b122be4578704a8fb09c48bd547b8b4218b2a3cc30f178551de1fb843ca8eb06a4379832a915f22bc405835e83870c340e154738b7649caa38c341276d3fde39c87371fed51be0d1802e880f11bc9979227095e1cfc35b81f71fa6161420384e6a6b30ff49ac546d8c7e4d42a35c04901294d2e91786af269550ee3b2943aa8d3037421f5159835245629ccc60708814c663b2850527324c62a33c6eb0dde16125bfc46f16fd29662ca8a58a8cb03fc22f5463850a01caa30c29300e5000e299852f0005517e32f8750814b14cc29780a50be60fd2a2ec7690cd1516e03483d30129207e02583d32835000e40f87771052203c1f7800307015166056802ea8af14c4296817b09825134425c83f1095515605380ad0fb9514e299852f0bd60fb293ac5330a6249d2a28c84f09813f7e7ef944c997706d4a268cbb09fd513e0da84fea89b14bc298812d08d1512e1f7881b10ad065602e839881471f7c051825f032a1dd2a0cc527283121262f583f289534c6c42484a8a80f03e4a035085843e4212a24c3530d621d428abc61922ad467e05b919ea88f177c2ec85848b9b06d42e646878d6e12ca341c6870d061d4233ec5a3071d094e2de82528cf719f433d8750a88b1bc4301832ca88717943344c9982a2054c85a4c979932325c10454418ebe087c8c7543f8d5a1aac2c2539f8c364e7aa1ec6350cad48de10d9236a877145c2a454398d5e1b2a7fdc6af1fef0e847fd81ff08bd0fc686d8ff707e148de91b8116a413085490454378bba50da915c75b245550de2f1904aa86b1d8438c54338742486a23cc6951791022635784b2810f11e427340018112000404354318ed61522a17c5f9082150962e18750a297452ca12542d846e0a3aa15d187060504ae24d812b092550a603683b2a84f086c1af542596960cc45a04c8784361d74643835e8fd318dc32b87e90505501e31c8b29280e0a0aa11c63527b55086049806300d2117aa0fc3b1283b0edc03687dca83701a404954198c561c82a0bc33f0eb22f4c91154158bfe1022a09c7350e7e1b3aa08c69d281f149439045e18bb61784825540da726400297bc16d23f23ff403992f6a8170d5c15054098d3a2f228cbd1971652501e41d87eca80b049c67f51458eba45141ad54038b760f542f354018bee41d2957c75b255d4fee1ba93fa97332b64534833315c52e4e5338af106762b5a5b0c75b0eae2d82558cb93173213d455853ff964a13d45395257806a495a74ec5991d3911c63598470a6331b9c98c532f8d664cba8adc63922b54a1e01c9286a7fb1dac882533d8dd64cf2895c6e722554c2635d930880e7171c039521d8dde48728e2c52f2389335e2998cd6a3e347d48f846e58a4e1b929e6d3cd26354f4632e93d0a7f716fc2c253f99e2a36242128f04a7ef400c1be41838432060a9fac017003e) (ReplayFast.packedGroup 6 0x4d8a418c37306ee4e0a381cdcf0e063d8c20f8da487d33a441b983e927823c9a25ac14d11dd0fa674883e9058a0b749e0837300363b6c9528e0e88cb42542a043e99d221504011801b06ee12d41f482df058a0b747d28ee108ca387225ac5410046006c1bc82df058a0b747df8eeb1c5e11964519095091a51fa1f4ce91106208bc2c1802d06d20dcc1ba837706f20b4416f82c505ba148c41b8e0f1a9a37ec70a8599258a0ae415b880f102e456425a82f30eee26944d18de308ca16d496483e90f8520de29184e90b0600b4011802900360dd41bc88ef0a4a123428c89af1de226a415b92c7096a268a418c37306ee47d441884c713ea2692418c5410046006c16282dd1dde38cc451947f21291c0e20b87028e4b00dc2c98baf04791c0e2128db68c4317ac20b86108a830dcc1ba9373276624ea287c02d00360552283c599047909162da8244885313ac41b41438a8226242148143131e00b4011802906e6006c1bb86a712fe188447887030a1e243410985068a1f143c01483730a4e0374a5847038286263c011801b005a00a421486a70c4223c428789850a8226241b984e909de52c406e890c8a0f544c283450f8a1e4892353c37506ee2a2a310c143131e18844c2850b244918862a0897f1312050c4c7893512b613ac1f3919b106e20d4419896710a6217c310890d234e095c8cb4621911a1c9470545418852050c875898e885324d41508143131e008c00d802d005210a4478862106e60ddc283c521087910a6214850709d2050c4c78763126a256c3118541130a20dc4b386e90d3a1c6a2a0c1432a01141e2098143131e48944c29519106225fc98c8988894b03c40efc21d0229050e0ef85071312050c48684e909da53fa214d51912fd077e0ef8607028624341b983770852148c4be84a51192036c82244a583be050c48684290a4625f4306898b0a1a261428389890eae24d44ad837506ee08742a2885f1066466ca7c897e8853077c303850713121d5c49a895b2a2202ec214901d119110a60a180db1219077e28389890eae050c48686a7126a256c1a684a5085247d44c284ed12f24ce44c088e90e0622b443387ff0a8a15040ef849f099523a63538507131210a40a1890d23ea2614276933913020dcc1bc868d093205244748219258e0b5489849798eae14b41b983790f8e229c381868d092110a66dd8507131225f46a8898b0286243421491f5130a20c61bb9519246225fa214c507131225f427b8d51131624d44ad8ff112f202eca8c897f23360f9c41a8831085125e628389891aa2262c1b9837506ee4fac9d68979227b17941ec501d81e23fe610e92110a893fc60a1890d0a1a26126ddc14329f9354628389891aa213a449a895b0c6e4f8c4744d518c9e141c4c48143121a1bdc8fa898509da35441b983771f6a51a4a544d51926a256c31b950f119127d6073843e8a0f050c48691250a32050c4868507130a25f427886f722fe262ca54860d1f691a9e1bb83790dba53ea252c93512b60dd41bb862f0c7211644bf414393ea24d44ad834d028626242968757042613ec99c89810d4e26140c986db1aa24eb48e28979112236ec4bf863910da127c2528ff9099536ee1b9837506ee0f6422c85cb0bca18bc32c898a9aa34ce44c0893512b60d346dd815f11d127d649a895b06ea0ddc07880f92a2e2322353c14313120ddc1bc91590f6e259a0a1c143035a1454a8341438dee050ca548d512a3225fc3538ff1119214044fa4ff186f20ddc37b8143295254644bf86a722b2259c49a895b01f225f427e820f018244f26a8c6f7028652a41ba837729f235420a1c3752a2a050c6a88ff1203a262a6a8c98904261d5c4be84fd126a256c1bb837912fe151442f886110664144439919b165226148ac8967299a107c6a84143aa2a2624109875712fa13f40d686f700520dcc00d837706f2232407481430a8a14a4430915920a2540c4b34ff192fa24d44ad837506ee485454588c88d4f26144be84fd126a256c1f386a71fe154564be81ad00520dcc00d83772a2a262c822829d01d154661ba837729f1545e545897eaa2b24d44ad921527fa2322a89c6070c42262c31a90e4aa230dcc1bb8445028625f2a87c21d21c9543625c93391361542e1118366aa1339441474935852224d2a83c02d06e6006c1bc81550925541625c88daa44b0ddc1bc9224a35718d48745129a25246ac446513da27a540e06094ccaa03142c4c754ffa3ea2612a7ec52312194eb625e88e8a63325f4464802900360ddc28f9319121a03a44c280c12759141e28391f4a6731abc99c4d51867635425ecc0c117b111863258460a9f7259c36d9159130911861ba837702121182a7cc63f08b147d60cf91f4a9ef1834872480d901a2c1aa7acf171d320b447a454f38e2a1c443a854f188621f72406ca6b101a2c2aa77c3351aa153b605a8410a4e7170c3579272a6b70c341848acaa3e314248f8532b8bea17dc3a840a981524caa94cc59925312a361d386bb26b504465468110a9d718a430e8584a9d33d0c79184231b25539e3868711093553963b086d296bb0784218849a8acf11742b34b5983a2448a51eca3d16b22d72a71c569028a3ff2a69c4171e154dee0b391fc9eff1abc9bd4e9d8e8e1ce43694e7b8206534a73ccf7f1d3a39ec2c38e788d371a5434d8584a97f)))) (q (q (q (ReplayFast.packedGroup 6 0xdd41bc844b07d610646e4849d1b5d19c624e8d9c87e70dcc1ba837706f20fca2b2c425082e19c2225c37306ea0de47ba849d1eb903d61ba8377089654648e580f50a32145428087030aca12ec46d88f911e622fc1c983e7018236aa2b2c44b01ea14543818501239654644cc8565132a232c1f380c10ce1112e3b5844b0a32145c28a850129521c0c38384bb1332267c4ce85650c1a0fac1f3899508c244144ae921511951c1e47f88db120223e430683eb07ce23cc230910511ca485445f4703805a008c014801b132612ec477467186ea0ddc1bc8dab093a36d207ac37306ea472c07a405fa672017a31cc37506e60ddc1ec85f18cc611022f7c6350ca1159628c890e893f106479e405f80be2454274849f028615944c089bc8acb160c2b8857f0af20d0447a814d244646ec4be450f8682481c8dd9222893f0a6424f90731371127e2bf85790ae2160c47a84bd0996265a02fc05f054613a429285190a4614344de89b9134626d43ab849f126a050c4af947912c60a944b6819d064e0cac12b873f04461db414c88d103a6123414d86cb1376172c43a449f86ee0cfc41a89b107ce421415f8e6480bf4ce402f89468103410436383d880bf017c24f8081099300b401180290036128c2918369935212e4477408180be127c4a884b90992017c24f80810946160c0168369056e51e40a1833f12010da6474836905be123448644c980be127c25ac5250947541448d43eb86ea0ddc1bc83ea893f146446d84bb121e112e9fe84ca87d73e7c24e8f82872b41cc0a1408189921c0c20c863880bf4ce41bb805f01021dac28a85170a02268c4de89b506860e544d883e7222a36444dd80c1239623421cac461220a54644af88d1242a26ea1b4c3eb05ba23a2040c08100be06b499c8517067a050c3f183430b0600b400d830f1202055415b89228103017c01680230052006c26487030c72106428a8369091a12d41ba8379010104be016837300360de444640819c021274703405fa67213a41bb837900be02044dc89b504264564285896d137a1b748d48757067647a43fa8149114e427434687068103017c1ba83790ce20204381812f093a35cc16f82dd1b6212346b2412f9aee0b7c16e8dcb091a35a2040c12f036602041ca43f39ec212747ab439586ee0de41ca849d1d16386c16f848d1f410e561ba83771cfe384416f848d1f0902060d98583005a0dd4040849d06d212341f58dd7067a0b4415b8143061e37d21b4c37306f2125c0d6850e81030dd41bc849f091a02047c882df1d0502060d981af096e084c251834306e60de40408e7505be3dda040c0a10a620da41bc803f08320dfc4078815103621bc1f983ef0aaa15842b2839508961a4c3ba8d150101127e0d98583005a0de41f58ddb067a0b4415b8143061e37e2097c4b706ea0de426480a10c7200fc20c837f101e205440d883f10de0fcc2aa85610bde17c479f82130a6213a424e849f08da327c096812f037e38043da848d0f8e3ccc3ab86928c730dcc1ba83790c7119c61b9837506ee0de44e091590a12142c4b989a913920cec2648703083218e6792849d1e3d017e99c805f0ce226e44d988fd097618e44cd483586ea0ddc8658a8b11a119c699c805f0ce11c0e1ba83791b1e12746ca46718ce212e425b86a991e618e447646718b0615c42bf8579136223d425e89970c731a9c26545b181822f8a265c37306ea03d684a83da80bf064c297933909d2160c2b8857f0af220d429080f504261c0c49a8143052e26f44af86db0eae48cc1a6863901f223d442f886b230a12f442887870f8e531c265805f0b6219c4354882107390a5e25c821303260a6445f80f3120223943ab8639052e461214fc9bb053e2342381c703137a1f061a0875f0426064c85485450292218484e88730d1a259a381c4b90e0645c214bc29723dd1c0e1a0890081eb064c1b4837306ea26e445e89c90db61f041a382110682132442987bb0ffe47140df81c10996112c01d812d1cc63c7c07a880f0e05214e404912c8f831b6c0c9852f06e60dd449a8961069a18e407c88fd02be12ec106928b0f82266c42984cb093e21b43aa83d90bca271a41ac4c5035a260429444c986ea0ddc1bc8f2f093a3cda250c583005a008c2b880290afe15e400d88f511de0f9c25088e5126a1d7c2a291bf10be1cac4198851089a127426444a187ce0d348cd863901f220d466b8853094213224c0c1ad005a0dcc00d83790d3a22324bfc6b10d9d25f61bb8379215a25e44b69159136925e61088193037d259e36d87590e0d248e49189bd029a0faa4adc8f90972270249dc5830ae215fc2bc88f5136a26f436d9416921b0dd41bc8eed093a3b7a478c29b137523a61ba83791c9a127472443eb86ea0de46f6849d1bd10a5e4288531093a128c1f54093852e024a464c1fd0ea1228e35882fc8a83067419343e987d20dcc1ba854122bd1c0e2cc92bc8a830fa41dd8541004615c42bc801b1766024a232c59925650fa638183e901b6119241bc9c909e227021f4c83707d11c0e016837300360de4381888d82aa125a41bc37306ee4faa418c2df05ba38d2381c3e9082600a41b9801b06f2143c249870301d23d0434e837706f24ff414c8529028645645414703882615c42bf837306ee1c0c38b862d106220dc14d8142906f0dcc1ba8357227a) (ReplayFast.packedGroup 6 0xbb6176821d124a22343af86a9062e45c487e831912850c5e492855101e60c5c49282ed0d520ccc19a863512ae24141f3844f107a20cc3d5885f1116149c8dc90c910de109c49f4527846e08e4293923501ce54221f3c3e5225625241f3893f0a4e039c31584428d530a544a94317862e24922a8c88d12850c664038889101220ec3d484e90c6a530c643942322d23f8c5ea8659084e01dc1c885cb07c2264218bc6a912590bb62a8894c85d70c5c18c82eb05da40ba471c7692885236e72582c91d3123661c383d891af392c72b82c11bb1233e10f90e49197086c9e14551919608e411b89250e720a3c0f892cd0aa1232e32d85508d5308ec11c8327065207e43a0942c8aa324942a8829505220a4c446823b0ae6160411c88cb0c0e18b4853851f0d52233c48280c111b2231c46286350666451a467c8cf0182244a354c607047608e42b985810c5a429c4a988c31262241449683330d51232e14988cb296523460ff828e9197445c9c648bd8436508a354c21b21da03ac9ed862f2859190619a94268aa3249414988cd124a08dc11c9117271a1aa44d58641051e07c42a846a9922222f44d68925111a268431a820f04720a44354897b12d20ccc9ed88bf8c0e09e245ec64f04721bdca558278911b0424325942c90eb0f9c894486f8c6a4efa429c19f2961212e16581ba906f039c31294b28dab1b9c42e42cf82920b3c36a483589f245c23e0c62b01ce52ca383c30f047608dc17e82fb0e6e1c0e0f790408dab08ec6f88e6e894706a425146a9847608e485346a7844e4462338c645051d0fa61f486d10d620c421bbc3772459194e00d869d0e7e50dc5e4463980361da42f290b08be30744056914c8bdf2ddc54a84f516e5160e2d6858d0ba515fe49f89530c1a255a264c6ad0b910d6e3ac8bd306b5130e9b984c909860ef46aa4579867e2a822b8c5290255159600d86ed0de2511a28cc5210e41132e2da90308993353c261c3c507963d6225acd931e8606d470244a3847608e4379832e894313ec384446b8d1a1b2a230c75d21e5112e2cd862c87e716541c143eb8eb6050a1f4c76924f90e562da812d20610de63b68bc286ef3f5c42a43758d620c021b9c73f0e390a7e36a8084852f181c8be41c3829a4f1a0a1c219216503d610e90cc81030cec855405f831646fa014c0e703b5008e9ce886080370fa499c801b004600a44dc91230036541a014c01b2a0e006c1b98379224623f424880290976050c040899a8053006c8fa837306ee0de424891170d1a1a7447e89c1139200a491186db067e200ca0b8873106e1c144d486070879008e01184b911c5008e02f802300360de41b984910d1a541c34e91f5137a26d4276893b02860206111876d06e60dd4040405f8b0615c42bf8579096e12f447a4023932e12e4476401ba672017c011801b097212dc476401b8046006c99c844b00bd008e07a801b0386132c353829700460a640a140238046037c99c805f097223fc274821f20f62184828801b004602ec1bb837901b6128c5cd88e722b2256c0c984a08387132c00d80f5138e006c47e801b2672017c01180db0946083405d84e90532050c3ae81c2852f26cca8688f280531d7c3ac89c88037146428a80230052006c9fe80e8825f0d04a62405f80be050c14f812f004600a400d8521052d0a7e097839500be050c01180bb07d6043414f80df137226f43ab8915042613a41bb8379134614a430691591f4e25b21f5c05f02860e544dc893512be008c05d84e911a22f8c478439580be0e5214bc29901d104be28c8023039e074402f8143137242742c185710afe0dcc2bc83750eda23d482084bd0d8e0f644cb405f8046017c0e8812f09d2143484e868d127504be292805f80be26f44c0891480bf24542bf85790ae2160c47a8217004602ec2748759038500b6261849d026219e4425846a80470a5c0118525025d008e1b9802d00be008c1f5841306ea44f4a544297805a017c01183eb0e2e104c1f594a901eb0dcc1ba913c805b00b402f80f5089500b602f84b9096e23b402f802307d6104c07a85710afe00b431684b50046017c1f585710afe104c01689810c5900b61b9837507b2017c011866307d5008e016802306e60ddc220866307e60a5c01143f3805a008c07a805f07e6266c230951913660e4c1b9837527da3d62230c37306ee17c21f9c02d0c72008a016c02301ea017c1b9837507e600b414b83d90897266c25d88fc852f017c25b84e906e60dd41ec85210a4614244cf890f052e26621f9c0f500be13a44e385210a4614244e5891f13860a5e25b84b90f8224d40a182970d510da612b827881f31d7432c402d81ea00b41f98961069a172c011805f06e60dd41bb844108962a2c4d980f908c222441b4446189d223f426485210a1208344e491c513810da630383690ca61d5429089c88897181c1a685cb11ae03c427486550a42148c28488911392246c4e0820f23890fce07a802d0046017c1b98377126a110430383690b9623f429084c9042e51c44e443698c6a18dc4d9846112c100b62e5802300be13a41b98377005a0da49cc90e286d312e445f402d8b96017c25c802301ea13a41b983770d4e110430388f30992084c2f7402381ea017c01680230052006c1b440f581ea017a1f5c37306ea0de41f5856507e6107c3388da287d7)) (q (ReplayFast.packedGroup 6 0x429c0e0827d045a0bac0e0823b04720b3c8538975066e2472116c22d0532070411d8239059e429c176825904f202ec3858be3118a0cdc46042598eb60bb431b8359045a0d5c0e082cf0c0e18ac872827f04b224440dc902c84ff0d6417686370c0e439427c8904845b08b40e0890b047608e416790a704fd0bae0e0823b04720b3c85382eb120a0ccc49642eb84720b3c14d81c10476429c485827f866e259213ec971066e2462116c239059e070411d90a7045a0cc4484422d867a07060e08929047608e416790a7045a24b212cc97b05322332116c2371d4e15fc1768259129a14b416786f7069a08ec116827f04fa09041528e4505d624c43af90fd10020c743ec81910636104c31588b90f8e3b54351859310fd0c7687e88010fea0bb412082cf063a1b7c1af862b0e090d7e3af823b1c8a0b3c37b822d047209e476a80bb0b26241445d93cb09f221fa175c3590a5a0a6c4a9875b05d50d6610f821d0426242c14c88c0838308e416782ed0e0e128c4c3891904220d6446a829d138a18dc3ae81c1017609e430393b70b961ac4a0441c18382269c11d8239059e429c4b893cb09d213cc36a89be86b3128c3838987123207044d3823b04720b3c85389710afe0bb411b810d01824e346bf827904fe188c4e2835f299d070611d82370ad226dc298821104720b3c853897103220bb431582790176037c46a80f1038220242a8835883830b3c176834d047608dc3dd81eb0382055c32044a38e0e08ec11c82cf214e128c0c587ff0fb218ac13c80bb01be43f440487a91006242446081972372245c88989129007062c11d8239059e429c0c88193118a25bc8dc911312d51f6611d8239059e429c3ec8969032224423ffc9650322242a3ecc7d9032224123ecc23b04720b3c8538909106a2592251c23705da15fc251827d1d4d128e383823b04720b3c85384a3121225943af883512d218ac13c80bb0e16336a251c70709451c2e16784e90d3a1c82384c63727b5128e16789310e120a7425187048e1324c43af8a05120a14b416782ed069a09ec11d823704720a8487e8623101209e40f580bb02ae4f2c320c30309d2468a2bfc57f053615fc16782ed120a25344a982990c6e1d6c461907f0fda4154433888b2192382c32b84e91292181c37387d88aff24c429383310a4e253410f90fd10121eec2bf86410e0b241441a893e8c83128c167457f847238f411d8eb7059e188c13c80bb120a06444254551860a228a293c23b04720b3c853892c894718ac474444f89ea481a1afc807111220243d482ed04724efc3b99188863f0c742a8831e859f128c29382ed059e0d7c4988957125a1c2c14e88e90dba254c303914912ae149c498844f129a1c1410f917c86bf0b3c251852705da09ec15088370a4e25dc4988957125a241444688e509f62532167c5271262128c29382ed04f615cc2c08239059e0a84316827901b625dc2bf8f46859f128c167829d0472255c496870b127e230c3ac8641100621cc1af82790c0e53bc20e8d9286bf230c17680bb229d0b3e251852705da09ec167835f0e12239c48547098e12149c4bb87ff05da09ec41e470991da1c2449648ed8a4e0bb413d892111cf1ffc41ed02505411ffe2b985810472036c14e87fe8e131c24227c5730b0208e414e844f01b61ffe13c91250c59113e14e911f089d1c2629382ed04f60a8448286dd0eb220dc8c58949118624fca1384f110121ffc89b435f89460d7c384870b92ae0cd449647098a4e263419c89648943067c288947e86bf0d7c293893086bf255c29382cf0eb20d7c401887309421c16176827b120a253427b883d127e088441b82a086bf0d7c87e88fa89431d6416784a305da08e425087090c0e09e405d917112e2246406d88ee89431b748b88970859f128c167819112590b3e29384a3035a25dc4ab88e7059e2024456912d130e1284828886124090b3e29384a3035a25dc4ab88e70f760b3c3fa8801114e44b4250c23912ca261c36e875724521dcc25042cf90ce149c25181ad12ee255c47382cf240a261a167c7bb047608e4896880310e61c144b884fb24522e7405d814904f2181c385868d1bce0b3c7224705a25a200c43991a905da1b743ac8239111a13ec27e89a711da1c1430382790176037c477ccad11a923b60d6802b00321a3416682cf02aa3752473c9570a4e128c47388ed05da09ec88e82a091db149c0d6897709d224b4446893091d30bb413d8239193609e2227d3fd089d239e29381ad12ee24b4293893111cb1dbc877888da25a200c4398759032208e4a77877319b521be23791fc8947255c293823b04720c9c0ce84a310de0cfc485486f8686128e293823b04720c9c0ce83290dae128c4988949120a084427a94c50ee645f2293c2990a4d1eae07386a9844646ba293c29b0a4e253417682391186254c4ab821d0c6e1aa449687ab120a088c41e8be30ee6439241ec4e909da13dc4a4893f033e532a3d5c6dd04720cec27d819121a643ec3b9c60719851aa645d82ed047608b411c854102c2481448245b39076456a2a8c2590b65149e3b9829b218a196c227c5730b0208e4316938d04f1111634e86d087cf1d6c31a90dd23710c661c38444862f01dc1c885cb070e0f7a176c92505da0a4c46142eb869608ec11b82391d9e3aec1758ea685db0bb449282911261) (ReplayFast.packedGroup 6 0x121437d8cd10cde1a4c44a8897103620fc44188ab1996131c424800d291d22ae95c92d318c222ac5ed4987830a13a46598977932a263a38cc7c306f60db44c192a709d20b34248818509d24ad463c8bf3131e30dc4c9844686db1f0c38c897706da13a4248895f08c64ad433589870b6a0b3462149878b2e06142098987262a0b3463a4989996a4ae462f49878b2e08bc40787c5059a261c2f585ed13124ae462e49778f861c641b6822f030a104c2748c5b1a4633242da906d262a203c4af866b0f8a17ac2f68b788e33340c39d874309d21c644bb8d06930b14d429c853716da2e3425e8a5492ef1bec67a887f830a0e1c29a853910fe251e5c8897b14ad21fe0c283870a6a21fc4a384b9149521fe29a853b096e0e4c5c547c393061cec3a184e90e324a9c29c85371882303c61f8bef0b1e261411886fb131a21fc613899106de1f0c40b898f184a265c6108485186225dc61a849d171d265e0c2841306fa0ef461a498f830a13a44c7487f988230fc37d89850b1e13a40c2841310fe3094a4a8995888e257c4c9c57d25a921fe4c6823106da21fa4c8c18509d216d4612898fa92a10f24c6c5eb0bda309c95c8c10930705244c1898ba56a258a4c1c1491305262629c853718f64a8c67149878a7214dc64492a31a252616335866f186e30c24c1c4e9092926064ee89d909da276a4adc95b152d25f62c58043201521fe2da887e92f712e425e8b7092e74b6466947b3842e1eca20dcc81093a31e20c2c4e9030a1d0c42e418592f6106c274853503ea07f429b89692562075c0a4896b097208640af897d030a1ec4431931b17020a6c2a1897292fb14dc20d897b12d225ac39d8305061a2f0c4b9497b8a6a106c5834977984e131c61849759a2e0b34640496f92de347a4b9cb4d09da2d4a4b8cb0b09da2c124b7c2cd190525b60af814292d7290c527496992ce2a842768a9a92cf13bc27d8b8292cb345c1718c3092c7258c6068bef059a2fca4b1ca9919160b2c620495fa926126a20dc41b12be338420e89628837106c4afd2a112bd258e13b8be092c34ad463a441b9a06106c670495f8a6e14ec82d8d03084e2f8214bc2970cd125763ab916e92b729ec54249578eda1c0ca5149538cca517a4a8c015202d253602391cc929301cc8fc4947870e2dda359c6b302ce12ba4a2c1dd22b11e6e40388890eaa18dc89d91b30f3619624a1c759279524fe31b88fe92771d5430691b2926b1e6492e47b382be1eca1adc6db09ea0d6a227c193089d24c6a1c873522a124b63ad8658925303c4485492583e23faa2d8c4f90b611e6e3058637043a23fc07888091002219c3d490552456045c08a907f050600cc1e7809f0b5a1e6a491c735218924860388ddc923f178c2ee8584923b030481f447588ea124248dc8e903a9245e15c82c287d317941f44915820e00ba489c65310b924460f38186921f13b457c490d81c2034c415490b843a433a359c4ad23f21acc15b4909852a4a4a482c7470e721b32480c5010a9e07bc90648ff89ee53da2ebc5bd046e1f022eac5d70aa6175247ec03519891a6e2df94248037006c34d48fb803653aa47cc01b273d1ebe00d87ae91eb006ca4148f380365162478c01b28cd101e00d840691df006ca3747d780361f5a476c01b193123a600d91b091cf006ca1b48e5803650fa471c01b22b9178600d85e091bf006c8ab48d580364e22469c01b217d233600d8c549193006c8ea48c7803637ba462c01b2471066600d81989187006c6dc48c18036474245dc01b22a922e600d90a48e47006c3914871803621c2446c01b20f1212e00d8eca907b006c825483780363f9a41ac01b1fa120ae00d8fd2805f006c017458580361612401c52323fd1ffe35892f68fb310c494f47c180363fd430094828f7b1bec309478b8e6e44123b2c63f11c51c9e27d8be88e17148c8814707807e0dfa382c5e50d5e4a72372c1fb11910d662b783588c831d548da40f98c6e03e22bfc0ff29e1151e10c85468aa3087c815454d8ed6196a283c0450a0d150e3af93a08a4f087c4e9451f815a522a0d1c42d2919021e0d1808688f31aac23c451b8ebe2d82289c6431cf5128e00d827b05da42d21afc82b09350d662bb935c859f13d43de427f8686150a13ec20d20a508b63ab90d0838309f4167822d038109f6167827d0ec60704311903d047209e405d829b053a09fc1af835909d609f414d827f22e224c21acc359127d0d7e176898311a61d7c8a7427d84fa07041af80db12520704167823b046e1ac418185251f8d0d7e0e0827d01b608e413c860706be09fc176893112a618dc183914486bf0a6413e435983821f04167431d81fe1f72175c51328fd09fe13f82cf04720a6411d90a7125a0cc4498427f859e0bb41a6823904fa149c17580f104fe086c18e852f032e188c13c80bb235a237c11d823702ba057c494856912890c76167827d0ec607048ce894884ff09fc498431b84361e8c7ea9055100e19cc393836085d709fc2938331118d09fe14d827d8a4e254c46182ed038209ec167827d04461d9c37281c1059e1d9c11194c105da0b3c0e08949127e1e2c116c51f12990706176827b038209fc11682a084ff09fc0e0c2cf21d6070213fc2cf03821d9411c862304f2146c9c6427d85da09ec15042598eca4632116c2cf0a9a070611d8239059e))) (q (q (ReplayFast.packedGroup 6 0x120444b409381263252093c12705920b1c1628c41000e47b467c4127854641f40934207878a081a093c2a3024d080e0099174824f049c4c28c1c824f049c5fc4093860a024c0938749060a1cec36741fd800e33e42458cc925320eec1de84a719b907d602681d12549049e003848d19f1001e00381270a55061640d883f1921024e049818517ea0b445fc418585ae0b74646409398322fbc1698c1c800f049c0c28413040614e43a4853b01260eec1c38849000e091413590b725c607f4180805505d20dfc20d85370cea01140fa82bf175907d693c81f48ceb33045db817f006e021229bc79710324b14417437f84d6024c29d92e3000e21240c2838707760dfc20dc185082630d46108c4b175205fc921437f84d6061404983870a764b8c42482d90d250ba627485390a6e1c62135c007109231646124245800e21240c28093070e13a429c85370256124c00f92b503fa2fec1608c7883fb14e429d8534800f07f400392b5109209145f982d318e109160fe884905820afc5f741fd800e1d24093873b090e1b3a003c8490cea024c2748185070e124c2488849000e049c12282030e920ba417f8c6902720e441ed85bd046e1d0c0fe8067009200bc823826b06590ba604984e9030a0e1c24984911092001c12283bb08263f2486f82e91862308460a8ba90e5a00e43c092be85d30ba415f8c8085d30ba463a8bb70e5a05fc02e80371826211a174c18508260114962880f103220fc3cb872d175a05fc5d24245830a0e1c1dd81270826080c3a4830118a2303c6248fc9258a2044621400789d206141c3849109260e441dd81270826080c3a4823f06023f24003901b06fe1f0c20d8cbd05d209143ed8817258a30c21bfc4e9030a0e1c2498491024e1d24101823f06023f241dd84131982320c174837f06fa203c3ea824486ff06141c38cc10b3230d2003c4e90922124c0c284130eee203c0038cc1258a30d2003c777101e20843c081270e92080c11f83011f920e440c284130f12106c63a8c8106fa0dfc2ab80068f13208c3c482e9048921260938c948e334a8c7e484908a6b16ec1dc4207893a1f0c947924c8127049c64a81270e92080c04983010e761c64424895f0a6a081c3674535894e024c38c884912ca049c3a4923f0a6a14dc5238a4909da292a4afc849024e1d2410180930602129c39d8c250d9e3f244af4965824e1d2410183010e761b3c2478fc912ca14d429c8309166212e45974849985a0b5c60047198e32301c16b8c348e33024c093874904060c0439d8c350e321b3a103c3bd091e3f244248c2083eb049c103820303ea07f464b8c350e333f2438c496592ca30941de8c2092cb21244afc2bf18f121261de882f857e31d238cc2bf19050db650d830d15c5024e2de882f0bce129c1b680931092333a049c12709d2080c29c87490a6e019c848913305fe024c951804b0092124a1b6c749024e48fc38c81f5030a07f48b58c6306d920be2ce897286db049c0fe8207040607d42538ccf06da325c33acc3505a232a21b6c849024e32545df817f1435049e1b6823f105e0db433a812690ff01240aa412786da061429c853b216e049c1c383db09d20614093838706da4d144af857721420a4c899412786da1cec3a48675024e1b2a424cbbf078a33d2093c36d0cea049c6428c2d10fe21244c1487f90fe212629d853706da0bcc0938fcd0afa16f467d801d082221244c3487f824e261c242836d0cea16f44b985e712ca30b429a85390a6e25bc4ba887f078a12745b684ed16dd261e1b68675185a13a424892b5130b30cc64582c5195d260e5e682cd175925ce274856f0b3e257a093c12719fe13a4363898b092925960c284e90e861cec9a3412786da08fc39d87490b96049c36549618b7a179a455cb7712f6292a33ac23f0d8e50122afd2bb08210db61b68c2c894f14e429d83b086db0db44558cfe86db157c1b68cf507860f3c5df92d9199d0db61b684a712ca157c29a85390a6e258433a8b7316da12e467a4675890605240c284e903ea07f434e871903aa10bc33a49618abe286a253c96506da049c4b089650abe0524274849313064ad41e484a692cb157c1b68c01091e25947ec8983079a0f244b98bc693073f6429c853b198232cc1e791bd176d25961b685cb1802123c4b2812692c30614209858310fa205c96284e90292124c16589608abf0db44558cff0abe313c0c283870776104c4b28c2112ef162c6e8496599fe0614209858d0b0621f443d881711064b1464e8965198e0b745d04965830a104c3808fed293626224b1c4ed14e122ae363836c912b0e1c1ed47c3893a406a38cc5350a6e17bc59b84ef09da2a5a1b6c36d112a080c3a482990e320c0c188471989d24b021b6c36d254e166c4b1889511561c643e1839109d2257c1ed85770bcd1c660c284e90a6e14ec0248719011d258e1b68663254d22ae80988958f860db40c284e90a7214dc216889526f2258a44bc5370a72258c9518965180522560c283871093121467a8cef19c2127426389848f874a9c3e19495199d1f0e3e18c2519ba13a424892b5059a31e23e1c36d254e061427485370a7616ec83b8719803a09dca584693830a104c6208cc9179a439c68f436da54e0614274836d0d263374a4a89768d270db43e18983254e061420985970e32261ca4a8bfb19b2) (ReplayFast.packedGroup 6 0x82409e832e96df18ec47a935496db278418489ce82df00740b74b61930a09325adc22103a92d3653d8674969328740a68a6a968f0c4474e4b3788ee00ba598c761106d1fee53587fb15b50c2e1858ad48d6707743594a3f947e2d7a597c5f7161f1bb42c24a3f947e12e45ad4aaf874e17224e8c21913a12a6634d83b494f71ae435a858494ab09ec17686490c8a292e47a9324948f17fc33a41838306151a521c6bf0d8a19d20b7c02502dd28163428fcc824f049c5a449f59a7e3bcc1e58efc8eff00fc3bf49dd9a9227747a246cd91ca1b324eec3c71e61276e30b90448e371d8438d49d98e7e1cd436649d3839e072410449cb936637624e4c16f04110ac61588584934b26947a449c79e6235241e08f22938b23943a4477f8b161dfa4e1d34d118d270694e86d10b4223924dfc139005d26f6090811b0411018e031931e937726ec6bd85871af126ee2c685931ba5051e0fc81ff028d26e607b82b502ca0dd24dbc8ef09c526d6134860489bf23c426f49b385ae0b6c74c46ff8e021bfc7de49b1836a164c90149af9bee123c78b49a9a4b226a23ded0150f7926b601e92cf135300f4a6b49478d5e4cea412c8f50a75163e2f5882489bb137425d84b7141a29741a08a3a89bb29bc5748341128d10e67488fb1059a3b921b7c36f15ee2c5c25e8a2086df0dbc1cac4b70972286a1b7cafb07262c42010c58f00ce007c00e926900421224a64847d091610e42848523085613740d592e3135626a468e836f072926ae190827893533a244d48e2105ba3cf24d4c2df05c6380a1cac9ab13520e546ec82df1c0d26ae7188e9b05ba3d321cac2e3072926a670d82e31d150dbe4d4836f260638b24d4d38b06dd26961718e0489bb13742c783d70f2e048c04b48b59f6238941718e908b731a1415b436f9d2e37641b78e8089bb0084244873d06a61d2c1a785b8846b1cf43a586ce80431374091858f00421e5c1a9834f046a1cf43a585b986221b3a11ac58f09ba048c010879706a6007c3638697046900862c783d700ce007c02580210d8e1af434b88b5046b0adc15e402189ba047c091858f021a0194031926908260f5c2cf804b004212142dc85e70aee2694216823503f61c640d6881118ce236c4d482df1f5126a64d482df1b8d26a6063879905be3edc7748f9d0262061211ac4dd0246047c2c78063134a49a4216859f07ae16e42f3857700ca008424281fb00aa012c38c881118ce399c79f8d931e6a3d0c767803d0469269e7a98e69059a3b424d2c59f07ae16e42f3857509ba00842c7811f003a49a42218411033e080a2dcc29d09b9032e25d8b908043137408f859f07ae06a42c78065003e00849719269019616e42f380890d5623943318443092a0ff423d41a98cc24d42065c1fb0b1e019c032801f25c60f5c2cf804b01961cd433385e701121d442bb8495116a11ec0d482bb0585032e26e812303f6163c032806325c60224065849489bb0f5c04b40cb8196137437249a39d663a9c3808eb093433a5c74987011ccd19be47884e48acb0d442b286748b1f012c1eb809489970774990436f825a0dbc2f58e991aea38ec050803b0cde163c265439586de3a646ba8e971d1e38ec337858f014200ec2f5839481a32314017847b01a223bc1ff80b8857f268416b82bf1bd526866fb82cb1d8d267e7128e9105963b924cec4fb09da2a4a4cdc1a5034200ba4ccc59f07ae51b4025898e932f02d42074995a7e2457a4c9c4bd288126464628124931f5194a10498d88de4d622edc3a70bb5262e2378509248126262cc9314930f128c147498580de01ac104498383f241647e2864308bd25d60a2868b185125ce2c48fda92df012438c49699056054c833487190e2112a4b2c20911d21c6235dc6bb02da4bdca71802f118a06941044921961e13b458a4007800e24824afc00723992536003894c8baf001c2eb469b800e1a6a4a9c00712a51f0600387c08153001c05448eb800e4caa460c00729e522de00391dc912f001ca40488d800e4c32424c00719c91a0e00386828cf7001c33d4847800e500241bc007289120be0038d189047001c9414685800e1a12408c007244104fe003813e8fcf001c46047c3800e473a3cbc00720751e26003908e8e47001c3914751800e41d23a4c00711191d0e0038ff48e77001c813472d800e20da38cc0071fdd1a4e0038fc28ceb001c3a84209800e0822065c0070d06032a29dc8e50d9d14e60238ce888532bd45798abd15f62b642148af88a6f001c0e28fee8a57003400280c4894f2abc4b4441ba2660c0a174c58b07050a8e033912e848b15dc2b785e683fb1f2c0fac77b18ed049e5a384b91469024e21293c0800f001c67c8127185a024c16e91ec8127049c0498cff185a32a40fa8c9d07924a620fac00711d5024e09386c70125049e1228c41195e049c16e8d1f03fa3032093c2dd024e322c606800719f21f9c0fa8bea848b0a8c65482a305d2049c6388c1d05c62fe41228093000e33e429d841b00924b8c9528ca303a2122c5eb8c9d007a0ef48a1880f0eee1f0c62380672521106e1518c1d05c62fe40038cf90836122c64e441b854630745d8837f87964a62174c12718e230741718bf90272001c67c87e717ae07449a042a385be30b2135ce3f0dfa22da122c2451862345c16f8ca6848b001c67c846308fe)) (q (ReplayFast.packedGroup 6 0x35a666588f49acb285c3db8a289aa3375494c8dfe845b12e41168a029a472c5c1168a6e9a3f09242644d1d8b1a464a5bbc303034a03da5b9c8eb19fd292627485230a1222a45bb8a9514922dcc0c9850e9a332cf43408c0d828204f460682b489a3134423d4d179f8212420f0c1e1092e15f4201847a9a2b308419f8ba08b831684316884b0b8230da689ce73295e35d2669ccd31d2132663688b8d1931341e42586d09a07068c6778bc899ff1a74a3d4a47a69a19ea2fdc5fb148d292e2fd8647149533ee26c849299f33ff4906847f296133d6466946499df1a740d14ce987b2536c5fb84d30d3533966d0841d1ebd2efe25a8bbe99c7088485d4ce18b0616348c84b379ede2cdc7cc4cdd9826266266dc70f192933660e08748949b29345b34cd3a7823daa668c139270d1aee35d823b0ad12c0e5818b06999f39dc1884ccb8c0217f45214cc9a64a1dac3688c95106e0c42663cc750a4621fa167c14d059d33161a986b111d52fb62b58bec955b1b145564cc39b7e3e5420e8faa8d9b189c3664cc19936112a65ec72b22f932d63b086cc99671d8438e4b4d86a62d32657c62d0a5217dc3774cad9e8637040d98e269953486c4ed4b378832370a23cc47911f123be3e487cb0faa1dec94a85831f151bbe47784e501722cda206c627186d102e9b2840d08161bbc5214ca79b9a06cc7194ca39d52360420c8eac993f4d942ae867486170c2c5784c2f864230bc15d4c9d95b62b9419a8b0a993715d42b685e698874ccc1af4a51949a310c5284c9987aa519264bc19d187d325639f87350d9532468cf9475252532367128dbf03663d02645d0112591322650b83351451320e2c6920296670d045994b718382023c5b8858488eb142423a88fa986f1d8461b4c81919a117a63dc5a3085a499a63cc57d250931d600b909298e330845d0833f18910b2e63082cb083235e46cc82dd1ad931862c58c6085973a3477182cb1c3d318694d8382955b1afc47588f4938714f455645658ed215924b6c4b912d9003e1e1800e8faf07043eb465d8cba270a438c5f710e1259e27c896686b315f41ac498d8dde26324ccc9990041255e18789568be310cc2f84b5d87aa51ca375c1671efd021e37580868f1308fc3c44a8d8b8a19d2121c2310485162601c9490846717e45ae400f8b12003a051c2330145233e31a88ce91bf2a348fc48c989f24aba423c5f5108d073e0e088c88393073c0e4894c9173187c0e088df117217224edc41313b52cfe82e8fae8563534c78a41a183420ac2541ceb91e0217b45ba460583821812088ca83022126ce4d98b3e8ff71fec5834beb97d63a425afce77184d2a265af833f1511317e5768c5d861a28921c9cae907262b9a542cf971b8210647b64a35946a05345424a8986862a225afcab3067a2d7a471d1d711c5316e273847d0cdd316678a8f0508423c42158c1c105620cb262ac14104111fee3fd8b0a98a33c141de8f0886bb485c1ae4c4f894e30625c9ca6915fe0d045714a79867e2c2a199c33314f10c2e1858a2896772e4c19e833716752e4e544833114fd0cce5c9834106662b82625c2af065131263ac91791131311e592834314e52d5e51d84bb16ad283650684bb1551310e25d8b7a856309a4158832a988320ac2584b4186662d025c7cb8f091a4b7a302c8b90c0930fe059826e827f124c09f812a80471d5c011854496c7356c7b683cd1f6529365b184b7097a29325b1cb6314811d8e47294088e3f1d8c38f4c3791ca2e043868674986b02d420546e5833e1b92619c7410e3d2dc603384c88dcb07ec372819d16e130c67a38d93084a3c8a35dc3530d752ea6334863b0c7a23d25bac59127ee1842200cba9265e00bc20085848f1309543c44949929215a25b7c7350e8219a24cec6690c7a2dba157c2af062117be2f7899d152e13bc5ba4c2d95fe2bec27d8a68971f07040ec81db009223a214bcb8f052e42645924b8f971e2bb2383c1f7017220d2061c03f01861c1a538c4eb09f229c260ac4f7182930a619681a10b720ca2613c353106a00bc1048141060530964778996971f2bc43ab90d481bb03741108205276a4484092882f171d2d6e8908b5a97432e845764c21963628a425c8b2493931e5c4e44c1d89e613bc5b34c19963a13cc5394c1589fa29ca609c04b28b52ea60b38ba8955f1adc5574c11a1ae35d2607c5a324cd20364068ae4981b0d441044c078d3a50d2601ca03145228640978a2298031d8c334874127ad2fee39b924897f31a4c09f849697eb3a0474883c51a692fce217925297df0ea40174b6389722d8a5f5ce711ce52f860e0802e97b72b945838b0120522afa5ebce971aea107c7444bd395c6510457d4bcd816600ba57bcafb143612e457b4bc7960e4eec5724bbf9406299c9728a7293972d9c5b58a8f09f62d9c8b88b449367272c4d982d91c592ede2fb86f4976351549404395944a0e545104baf93aa01f45344bad8cde282a302c6050b092ea623984ae9743286425c8ae88ddb1bc4376891e973b0e1c24b4b9b95ba1b745924b978cf61a0c24b4b918e86126a5c7c0fb03312ab65cb84fb09da2ab25c6c7470e721b3a587c5bb0d0d1cee1a886750e762c3a3a5c74b040212ca5c5cfaf1abe0f2c7b84b839a860f2c7824b8191ca1b2a5bcc13f08f51bce37992f096e323ac37a432f8342) (q (ReplayFast.packedGroup 6 0xa4c0c4c09b01d60a8436386bf07b2012c2d2808f03121a046674189811e019c63a84a30d8e07044618a43051e18045b8409b87d2101418886b1013631d41508189245e1dac66481ef07ae178c2ee81c904c20a24142884906050626075809b0542486c13d8405062247e435883bb060a26944cc804b039a0e1c1c4932517921b2c047827104ca0a1430b8d1f0ea639dc99b89a70292122c0c48b0317ae30845d089a3067e23bc6c993351e8d062603b94ad0311269e45a8b0317ae26747a28f3f1e923cc40078f46934b03ac04d82a1080a0c443588c7507b2178c2ee89a5039309e463a80470a7234342518e770ce24cdc24884970392080a4d2c6c90d62070413082650512212448f8b971cee427a202c3e90809267616f93a68ca3269473344058ca2026c0e085dd07ae03ac150921b12a210149058475285d101632885e3108e026c0e085dd0b0a1b241eb827712a6101484f80c30405254e21f844b11ce1c72418c8311e81194604d8273054219440e6cc750399236e0238d0d130d1f5e334900526c91056542841519c90cd619a8ada8ca303ac1ec42cf894619c2165c8eb08950736025808f09464c94033828e818701240e681c712bd026e046808b024604740e0865106221ac45e688e9041220d405b8311011a0704091811d011619443588bcd11d2082441a809b059e047c08680eb0776116c46d81ad0fae073c24589db0596364c0618f2291d307dc1818285203244ca46dc08b0ca20474091808d03820c445e6896f26411bbe3658683123d1946167811f04f115a62ba90910ce10b3e139808d01160704091811d023e0b3c3eb8693005e073c24588e901d602e41ec84310bf20a74292844a859f09cc0e0808d023a047c14e80eb059e26642b486af01124cc468193bc8ad30b3c1c380eb13324c9464a85a327fa0704046808b0246047408f829d062225bc3588b311a0618b465786ef0afa2de424a42cf852603ac0e083d9053a211c48f86c10bba178c0468123023a0b3c3168cd926ee10161ac932087ff2a043288b3a859f03ac1ec81c1108e247c99786c9011a022c091811d17f200bc1fd865d12de0b3a075c3d501d60ffc202856900d2023c023909f0382076c46d83a71ad209e246dc6c511b60a8413c8da304ca0984521867b19b6143437a48dba5a219a22b4c069080a023c023909f18ea0ffc36286bf01d60f5460988db062209e4142826504c20a2407b8a430cf615a418181ef245e254ca0486f5133a411426c84d30925267612b87fa92a7111c4a98cdb0de9254e2208ce9088d236e0e086c5133a0a8235dc08d0fae12340e74405852601cc08e812306224ff4046811f07fe03ac6098069060a070413c8d9504ae332c05b8441208a23d41d18bda87ff0f541ff8069011e011c075927f0542427c609827904c210321ffc29300e6048c1888069011a047408f83d519924c940758c13060a070413c8d9504ae02dc2209045063a2f6a075cc1300d20704075811d0246023418886b1080a0a4c03986bb1b2a2034091811d023e01a413983fe901b00945bb820887ff0a7436286b1038207dc3838b8f0e320ffa205c4790b7e30da1ffcb7308620ffc09f440587aa0c443588bc9264a03ac0468123023a0a740e08c1300d20a4c03986bb1b2a102c2098bed17ee0c742028c2504120bd43a2d3850bb7236c16f82c51dd1102e18886b107aa1b2c075808d00d2048c0e0811d052601cc6ca8e5f1826102c206c4971f824c82205c0eb011a0c4403481230382047414980731b2a026c35d93fd023e043460983bb12de25940d681cf05ea148c1658b03134d0b2e16582df058a36140618edc85970b2c0618e7d0592391a165cd7d059235ba14bc61b081903ae1ea8069213e09cc14b82a10596153403b8c1307aa254463a8069213e023c0238273052e0a84165862b08260c440e08607060a102c34686c5155a0e9c2e3864907461a6c14786d70e8a03ac8b28fff26d252c427485db151220344858023115228fc7d6480d8a362ad44fc8a3d19aa2d522edcc711e81102e2058577074e0d7a205c61d0c520704a6a8bf704661172165c31105961ac43628b7285971ac49928c9517922fb499082f3051e07e4830832d27250a5e18886b104e601a404780470062427c4a881c10c0e0f5460983bb0c9e1da432f86250c46186430f829507d2254c33d858500e6169c2ed83a30216102c14b9117059630444068b499e4615e616e8e0c85970b2c192c32516a60d0c5434325867a15e2165cb491aa10a5e36b868d0c9e0c4463a830505960bd407b8fff064a04ac10484e904160a5c608880d1e46345416e8e0e901b318459b429798e20a5c4068b5300462d3a406cce7067e2e1a165c6d7060607dc0f7832703a620341658daa901b20349b48c709b5f1b940e94dab86663c8a674c3ff07ee33a2167cbf9059d3696389870d1699368e3259380979b0bd462a8bcd0411105621184149b3b0e8c1fc858497a3116ca32864317a1134624d84d1092d36661888b8c9b2b1ac46134d91999609ba2b3c56700e535fe15c934d1091315609e8c549af718f42e44189960e062450e484b8e1a1e244254d798ed652f26bbc3110ed635ce35886ca9acb35945124307942a0c1c50c4d6d836a320a167cb9706bd08365128b23164a29cc58e8755041a0b3a6b2cd651405) (ReplayFast.packedGroup 6 0x11fc91e41e195f229a4571812f15fd05f65c18f0e822305f40bf8d2c80e3104c82e927b176203a2036c29d052a0a6c2f281110bb2177c3308667038220940368ff300e20b3c787836d03c21814a5641e1960e2b944f38abf143a01f41bb40718d5e1b3c24191fd267607fc10084d080db0a740e082950536179408885df0bb2199c412857d0cc20e346788f0f06da0fe426183b1076e01cc289801f00e201b41ba87dd27ba17fc2018b3f0e8611ec93d81e103a212421c6c295053617941c682cf07f35294183438d8382179408885df0bb2199c4128b83059e2bcc35782b1192617ea088c111082617943308667053607042ef85d9104a0fe4028848b091e27d4a098837059e193c183838c8c07283454a43f98382177c2ec8667104a044420985e50cc20a6c1fc89a709860b3c4d58cf10c0642bc35885fa87f31abc367848d090e10f41fc933a871b351478d8e5b1e3a3c6401b85930f7a08f2088c5d90222167c2f286610cce0a6c14a81c1071a20944fa8725059e0c1c67886b12692159442485c1004a238a392c1110cce167c2ec81c10bca0e3441289f50bd2104c32782cf1a8a3c6c3928e5a93eb1abc36784832676144c62049a7876e0ec403683f90fb91aae2f68724822317943308667053607042ef85d9104a044430186058bfe20dc18346038bb2177c330866705360704220843d01ca09c406b86ab0d9e11fc620836d098610cea0e83b0822307042ef85d90cce209433081110c0617fc13c843317e22e42088c4130536193c220843d04e2039c29086ab0c0a1b3c08889f5134d276e932823c85630ac478249ab9e0e4f0472d460583820d4439d873f0c0a1a1419449a795063bca4d2c41f1e15268e6a1817b1bed267e24482288deb180437a499995fe445457c494998aa0ada3e0c2390f811aae39f86ab0c0923be5c6859d26a123a633a864d9046193226ece371a5e137472148b9906e3e4a429ca7b06011ae632586b8901b34dc1e38e848d7304241474395a61207fc83086b906010b3e57b8395097a12ec58b426d84da0b3a3ffc91f0ff717f430087428acf159c1f0477180e60f6a3a9d43d209a2f52396c2df1df11aee27692331216217c0f2885121b118e61c38b0a860f4d6c18345c5919a0c722e0d12f003e52e22bfc78d25f202222b8c4f513f9137672a82071cb113462fd87dc89933ff43c684ad095e171497c44998c6e43a220dc5bb0bcd103650d83091599102e0a0832c880b1dc45e143f798aa0ae21f4d17b206d0e2615b81dd26f50dbe92081dd28e908ce3b6904083130624526420d988e08320e4c52916f212620e3c497099e126a0d5c0a11d7d026e04d8353062106261dd8a5082db1ea47f1412b92de1f9c291885281d72dac5a28341151d026e04d80970246047408f93f525d24fbc075812b0d7e05b40c48049190a2d7c188418981364fd404b811f023a048c075812b02da1b1435f86c705264ba434b869d0d3e0c440c48d9104f1062673b8095009600c404b829312924ff408f93f527de338ca3a8571275e17ec2c285a727ea15c4209899f03123c8c9658f4483131374093833f067a2a5a0b6cb3d01ee0bd44d58208825703ac04d80970526048c08e811f27ea4ba49f783110d6204ac024896f190a20d4408816d16bd04ae18886b101d6026c04b82930246047c9fa92e927de04ac025802f0f2e39dc4d5816d857215f48d0412b862203ac04d80970526048c08e811f27ea4ba424b816d08de1ffc4a48ce3025505b604d80970622048c08e93f526420bd41ac84d1041104ae17a8209135606aa075c09b012e047c14e93f525d24fbc0c486c70d7e1b142d088eb01d601a4609840b012a51ec0248697155a0c449fd816d063a0fdc2bf83ad025505b68de816d19f103ae0c486bf0d8a23ac2d0809b012e048c08e811f053a4ba49f7869719fe3204075848f12de123425094b081d7062418891f90136025c14e86bf0d8a23ac67f8413023a1a749fe86c704e60a4c08f810d27ea0c1407581c7132a12245df84dd1f59071e182809b012e4ff40e341898136025c14e92e9031201a46099273012a01240e4823306de2fb466092dd264a0c721b7c069012a01246098097093613a414e927303924ff4139811f021a0c1420986290a46500c1b7865115123eb425e88a926d50dbe32885231492267451a8dd8839b0f2474a41c98c4e500c5e4418984e6026c04b811f021a4fd497493ef060a06244cc804b181e00bc63184130c5610b49fe80651516022464a9325099223ec62581c71f5a07241b78f30839307245ab84bd14590726198833f146625ec5a141c795ee2f4a0c4c09b012e048c08e93f525d24fbc18886b1031201244b787e7190a071c0ce8d1716bd0626139818922f610320c4c31123f2125c951932081d70a7496f90a319c614940fb852317a22fb46bf841a8137062404d80eb053a070436386bf0d8a0f6402585a5011e019c0e486690c722d1c3408e7683931a5c45c4189831202340458123023a047c04d80eb27fa1b1c35f86c507b216940e481cd0472095c66586bb06222f34474820905f220d424180b704ce2a2c39684c90e82139c34e88d909120ccc7a18c4f0ff507360c4811f04f2026c07586c707b21b1435f8189011a022c091811d023e23ac67781c106221c1c0e6880d184d073646c85c08393)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b2125c1c10bba0f6c23a824b1492070448f83db045a080c20985db146a1a148fd853508a60c4c2248a891c821e14744424b8382148c21f81d929da124421f84530ddd0666080830f06ca030c0cc93b126e24c5c1f182cf058a1baca1c8b3d1a7a0f2c76c4199818604041f1827704e604ec61c836306ca0c3c52481c1033218a430e88e517021a5c24f8523087e076435486e5119a53b20cccc79075632549928c2915050406061819907760404082c41b098504060cc83bb04ee030c61c813b04e6342c125810105424ed498b93b107764dc416786af241a12c416e82df115e2ad425e847f090e0d6471341018d72295414781ff020204149af83b329ba2fb4375920d0962261ca58848100a5092e68583bb038209cc3c6905f0b8e284417c8aad08e232541948a82833309dc0618c390276070450484cb108e09445248199276a03745c986c10382247c1888303055e0cca0ccca490382030c13b8c391412094409d84cb0b3609cc15086830352179c3a8828f049607e40f8810103322e4a341c2a10382030c13b8c3914120944423813b0996166c363827307b6247c3418523062239442488fc70d1650aa341c6c70d721944188820311be14d2128c8470d92166c363896107b6247c03982510a160e8434188710921282609d80c314920f8c48acae3067e2bfa47ccc79150521b67a28d491cce4a5c7984869941a12f425b8a088fb3308425c8d228def0ce4532424d849a3e4c85c450b8f1a535485b449f95fe0d0c53443ff9c1a4a646ec43f38c6e21b21acca29144613b451241038206245209dd43b027508060e0861b0c4e1d8a09dc277018630e41ac81c10c36189c472869d2812106c12281a90ea22304a7386e90dce124409d847b23f208043a243598382186c31388e50ec21a7431586f7018609cc13b86070776194c434885d08f223e4274850b0a4a172c33583db187229444e2862f093e1f641498299276a367c625936906220c0c668835902aa00c41ff83f3160e2b94581909894f32a1c19b8b348fb30704329885d0a16030c1ed86270c361d8434e886904ee11e461c89c5093e18bc2e584e9077618ac3ec8a79151230423eccb0716122fa44f3449f88a61f621f9cf2307e6127a55acfbb1ee60f346b04a979ce6108c6ba4a89a5322a1616f8f7295071944633874494e329c460c4a81968a0cf45474a7f8e7217221b9c73706e5226e31b863515811e263c488f8810f021c159449f893e366a1f9c3f30b2a226a20dc59b083521c62dd90610b360a3485b8a510fba10c44384a7b996e4a6460d4a7998224a64791482b817220aa52ccf99079a355a528c78d04a22d32526c83d0e391a268fd8fcd0d12487a524cf232532399a521c835060528fe73793c11e5928f673592991e5128e65a08b4a89c3067c2704a358c3a0e9c6cf868511f528ce1a694868187030c839809a8187030c516c30f0135030e06183bb12a507360e68e72933b1a64386869b11f1254e870809a8187030c3e1c2990135132e423844a841b2acc19c8a7e8187025c04d836506c60d3c63a81c104ee08341d584cb10fe427c3e180c300d2260c1ec884712a5132e04d834f06ca083411683ab8d7e2dca116c4cb092d083604d829123ee025c1b1834f12a231d40e0827304ee104c106887f213e331c0d68f5b00d20eac35491fb155a52c4224822c89af00fc6ba422d8bb6364c7a4822d1cc239ac7318e3919162962116c03d059a3adc766949924b908360e086290c3a2394315841301360a4404b836506c60d3c63a82770c0e194434688f50d8e2cf434b83ab07b24fec6d7808f07460e9c34d936126ae082426b899d184208341168d22932f17e44cb49fd981a0ada4e5d21b0f1a1ae24cecd4d1e4e4f0473446518ca2267474c866785c23762075c0eb13951846333861093f334ac6a984271a4d27d647884e6871b016c2d6838c939b299c06089e293570ac45794385870a184a379cfcd0de5212609c8848934f1a04451430995a20c24512496383822ea2457caed067e2c92383c07d043a43342a346f58eb222ba191c3230de915963b481c10aca21220b5c16b0e0d1ef603e8a188e4b278c86089ee8e0f041c9cb4669a736278a333d0030701181653c8ae4866b2b94585921f066917fe0ff870683ab07c447681d48bbf02c410444dda43e45eca0a400782a20714003802e89a32b5c19c8af08807039c3854213843a084c4e643f989f6258a036c06d03820ede33186191381049e0938b57097a12dc51c43b1852a01ca1c6d08d0ba10dde658934084030aec93694e080db01b40bec7691d3a19a2038cc89143101b603685e50bbe1764038820100260ddc0be41f391460c1a0bec06d02fa1dbc14d8feb03de07861ba830680e301c40be85e5052a0a6c03984c306d901c6036876f1fd607bc1ba85e502fa01b414d90af1716130c3b78feb03e607c486285490cc20a542ec829d0a9a50ec1fc93dd06160edc1d88013003a49ec3ee80710aba1d0ca5b86fd1a920f2c791417d8bb2177c2f2806d02fa080400981e106ef0a5482341e182fa078403642018a9a0e3a0f0c5e50bb2177c3b78feb03de0dd42a481c10a9a2094245847d091208041c7857d0026005c1db82b71e1e385c26e417d80da1dbc8628549053617942a6943b0a0205f457993f901760782100c6af2696) (ReplayFast.packedGroup 6 0x13ec58e473b8e7621223b8c2a30ee11c8e81182f728e9197e293865f14751ace10a8a3288e700942398c408d1747e435946659aea371c1718d668cbf08744e845b994a216e2085c0a70215171e41580888037006c47288968ad33bfc72e82c51d9114d639b8a7e894f305429a8a76874f0e9c2538a9d156613c4555424f849e4f848408a8c8a6b13e4592415182a21c8a285c53507b50416082850b0acf18945a3450b820a142c14d83650ace0d3c1d54567820a142c14d80c30b460d940e085670c362e042ee89970ca1159e082850b0536030c2d1836504e64e943168a9111f1142e08282770c0e142c2d085670cca188c30c865f0cc60a5434681c10136492c1f183e10cf6123c24480730b0a472455781db096a0edc50187d914e5159e285869d0a16041415083550382171a285c10500ea11c630c861f038219943318b80876f281c7a043958c362712082c105076e18a430e81c10eda0a2e47286d30bba20920a3c28f028e261a082c3b70a9a11c40e083b70c5218744728625054218ac13b82730d2e23d448f88c32112142c99f822b020a0a3c2e481f9072a0cb4183840b151104161aa828b04920c1c4a481052745142e1c38b4088e307041db86290c3a189415082730da22e342ee891f070e11c4248868b058511c61c381c10862148c22e847107b6430c32844719456142c4688470876f0b542d0827303820edc2b3834f0eda15a430d870d0036239441194e48ad351ec63c85f70ad11aee33189c08acf0b5434e82d504e651ec63c85f70ace15a6662840b0579159e5aa82d50b424e94150835528f617dc3a1926b18f22fb413b827303821dac2b481db26d2117415e84b508161aec1c584830bfe425c2b346bb89262fdc1f1841508c611bc03b8a9d153e2a8454d86bb13ad15a616a85a1274a0a841aa947b0bee1d0c9358bed04e611fc244845d17ee0f8c8fe8ffd03fe15a25aac2d50b424e94150835528f617dc3a1848f16812a2619993a2937f23cc5a582c306a21a12058c0b1190114ee30d86270ec214ea2e6c1db1e9e365c7a58f390b9a3822156c2ad151117fe2ff83748f131a6438687130f11259e7c48d5b1d264a5c7d946cd8c361c54366453783f614da479d21913651ade93d88f2874f259c1d344dd81ce4cfa1d2c61709b902ce0598c2e85d7067c1754107820e0e92136c6b704d91ca611d89be863f1ca418f49b98d0226e25a7c20f227d2d364788c5a830712f40c1453783da14da5a5c9b31f9a0b0a429c5ff10a52cbe597921e905707dc0ff882a836f29340dc81b71ac52d1e1c380c28357027c0d54b43802a348252dc15302a200ba205c2b708160ad225ac4b5195929366f98eff036a361a029c0e500a50bfe2ff82fe932f168c2458a4c8427086410945df932e177c98946b58aee1ad49a44723847e0954391472d89d6296a16ac2d50e592d061ec83e300d2427a59dc4f917b11cb6a7a872d1cad0b56a7a82d505b2399a59acb2f0659128e25182a094f7315415948df9b3e12b21d3d36711bd09b61d384ac80eb01d42a6826d0186168c31680750ed633141884a07940e3892515d061216e0a3a503c2dd1d2109b6a1d8074828b18d431b8a2a80eb19440618277028a09b44ba81a304e607042458051090a05447e38e5112a6066c01787450d120bcc150807508ba4f244c349758b4618ac810819884db09b43284303878e3e22136c0c300a24a9406185a3028a408430e81c104ee01444728a7b054230e4115815506221c6409a828b0605051613982770186168c50381a3070e4e9431685f7028a09b40ed813b08fa0a841aa86710ea2026c2b3426d8186168c503838704e605149d2838b034609dc0e0848b02a239440cd802f05420c441238986828b030c2d18a07070e18b41c58273166a2cec24a8b411f8205144ba826d05412d067f4833327092cee061838b254a1d1259ac5a30c5a17dc63c81a308ee14a48bd833305724e12599c3a30c8e11620cdc19b01712a462fb83511fd230a41a982f711d5281e0e088690ca632ca434c0c309161942301c8690c062a4425c8a0688eb1174039847495ef040c55ac8cd0fb92a2672f802e8def1bdc01d80411ae91bde6ec803d1acd12d637b84b4950f33446214a7b84060242528c351056528e67918a3588ca399a506d1fb254a088c4014a099cce06e46ba48f3838232c4479499d8e26267209bc1370665256e0a481428ddf1244377847a928b383471483cd1a59001e0e5800691bf2e1c2798b9490e3251415a47858dda0caa37bc1b70372359a377d38f0935147639590e4841b083419b93a8844b089428e91fe8dcb07647ad8c3e8d070ccc5398a7722160fe2070c0d301c200ba09bc04d26824a9409b83268b8f2fb455645b38662299223ac45b08b2041c9ea41998a4a076a09dc1f903e2074a080c1dd092d030e061813b020211d40cc849fa6e2127c1e483cf1a9d127e7b783cb1ab911d6a1885150ed6132c8828bba83330664080813b018641cc1f19117172509464ad8a3904a22cca17cc3430ded0946189833b12b5092e2d988908333040409d8a7b033204041258a7b0ed615341d5424b820241cc6bb4199a8621454265410586520cca080c0c3033204041dd81048203030c13b8c390332211c09d84cb0d821b1c080830f05220d941b182730496091452485db1f9a)) (q (ReplayFast.packedGroup 6 0x468ca7242eb803650420ccd0f920fd006e00d83eb25d218ac04b82eb262609cc8d3827727ea188c17f80c30c36189c0e081990092318c42982b305790fee3b0884b1969006e31183fb05fe0cb4061950b0c36189c0e08761196a1c3400d82a087f7088406d85251ca204921f5c10501b614940e742ffa8220bfc08280db07d6122c0e743eba8220bfc082819981b606621b9c11503be197a1b5d33108e62fba1aac52706c10cb6292832d0d3a503c1b98a9b247d0d4e08288c0865b0cb406d80e724a60414a08432d8a4a167c0cc848f00a23374a0c8721071e04140e7848b140d0bfe9308974855301f44f342a38b26276a116c59f12c107a601e927725b5059e0ee924124010346068816683c712f42a141c78c1a19520d3c3e5226905ce3ab895d02e648ea0d2c86503ce43d20b9c1e703c607a40b9419b82be12ec904416787423fdc492845e82674f6440487a910764b9c08a40d187421ce43a393048173142c1f1402b897a0faa013c02707aa254c01383d525c62d741d7809500920a74a01859d1365009e0918027005648bc09980d123f228b405c812b83123c3a05cc0d1145a022c0e0808d01a2048c08e888d005e17743588353023e0b5436188f50ff617ec2ff80b905fe0a8c14681a519d5034601381330382048c917812b0056337408e811f0336069c0688189011a022c0b3823517f2272401781a511e5059e91781890bba314468c88f50bd2059c12a8cb7191e305c636823106d616641be85b5055241aa0b3c7fb04f103460d381c102461d2c04481670d1607dc0e3869701a24ba43f382be81a31b0c357874b0382247c3fd80d0838f1a2c0158f03034f048c08e811f0d8e492c0d3948501121a2c0fb932112de12040ec41a7a4961b1c0cd802702660704091922f19ba04740c4808d01162fe4116935712c9066e0158123023a33c478786c7116a10e4349896f0d1629ec9ab8810826700ac0958cdd023e1f0c9fc412b825633740e0859b053a030c30d88d68257048c91780270b360a74139802b19ba047408f94ab089631e4660926b274a17dc046808b01860a4c2e382a30bfe04ac6498742825708d45fc802f1392066c0d386ee805700ac0e0829305460a64013812b0d861af42cd8305053a07cc183868106a633144638da5059504ae0918293054600ac14c8027053a09cc182811d171a08d4a0981f3060e31543588375166207dc225832d2971034608f808d123e17ec2e3402b804e00ac14c80b480570c140138cdd0246047408f88a5208a03442ce812b05461af4975813308be2f442db8643005604fe8eb82fd0d021612015c123023a1d3c2ce829d26a2190c3618305139200ac14541338d861af414e8133027e071c1a78306838f17ec474413f86a620dc2fd864c82574114452830506aa486c654847f09aa23bc104813304f60bb41aa859d0d7a1b0c3a18c9f051a230c0b7868105f90346149811f19ba41144528305004e048c5c6946509aa034466e922f208a229409581d329b104ae18294130e35034608e8123060a009c08f8cdd208a22945c6946509aa08d434987970092504c151848113521ca4068850d12dd03462048bfd0afa0ae205acae5061a2872013c13f19ba047c01384410382166c54f812b0826048c91780b50d8e1af436188eb08fe0a2ca42810d059e071a05ac12b0ca1009e21f8a9f02560fec95b865d004e10042ee84110116023466e8123023a125c5438bf9016a03444e4895701360a4c35a441191ea1af436185fa804f160401384108cbb0a74557440183820224032808d0bc61774200425f8bda097a21fc509027d071e7b58dbf1d2232342cc9202827f2a7c09583fb19ba047c21f8447027e0704149865d038e33ec3a1413f87f604ac54f813f023e3374223843f0bf252c401392e9265e247a09fccdd0246047409f49a9914626a254fc34f01360d4c54f4aafa5d2326c20848ef8992461c256412b87f63374091811d023e0704477812b15430d3c1a9924b153f0c1c649412b8d2604aa477c11f25d22d0c29181ce87f7047422f83fb0b6e190c477808d01161f0c64c8be1005623d2477c953023a117c14e88ee935352144e4490193524cd23ecc73918651ebe2f187ae8e7f1cfc5398b25162e11bc3ec473f8e7e13ec2778b1b08de2c8239fca6f14ee11bc1fc454f8a0211bc480854f0e7e4c7254ec03725112a6e31180c2837b083c06081bc9523014453f4a8d8382296a544ca891ad6329a544ce091b2e06d47a74a7f8b3e0e3a528ce291f7628ee1718e94946749840614a07844244840e946858b46030a2dfc5bf209118566b08fbb078e3e3a2b1c3c71b59101e1c5840686471a1419186748ab3158c2ac86149183326c2bd859b27a2330447288c093ef164c888933493af4f4c73949aba65226aa366c7170d992746374871a8af715ec2b985e6938b070459a483d838220f465949c1893e493c26145198d3a1462218c4310925235e472923e857f0afc46b44d589aa30d2377c5290ddd15be329871a8abf284414786b926d9136e2b781a8816b02d426d855e912f225c57d49998b2e22ca4cbcafd0c1a2bfa406c80d079e0f0c69949498412315405948f995ea2bf4534899915e5234607f8bd0912f2be42778a688cbf149c32f821513ed20ae5918b070c1a2c92412c9e713e218344f947d989ea) (ReplayFast.packedGroup 6 0x145429184130912030c0e0859d08fe1b0c35e869711d61614145864b0b76521404b84c3059e334a279caa10e2e1674279464b8382145428480270e2e181c2ce8489053218749b486c311ea0a2c2dd84c311d2197231fc3c126f9150e2cf85428afb0a3489744f3a8a24e942be447580a24a921f9c051009a111a165cf271ea2024c73441c989e621d20b5c34d07e504de2df904508820c9207fc63f0c960a840138aa10e721d1c31f82cb0c96190c3a0833303820a8407f88ef04e20364067812122f60fa4194813711aa11d4466816b020e4d44122859d27fa0722477caa10c9618fc15087390e8e0b2c3a0832506660704890832b119a41142df88e8919b167c46682af0d022e32474c4c307b62e4a1f4c3e904f1235e1998206918300dc1e78ce0916b164c12a48a1853a01b42f28096912b1664022823d0fa2205c44f48718eba4d3a434c067190a022c84f484b80b6212c429485d81360d8c4af4853879e23f2425d08b12e520f614e8a26901b0f2c7d847fb82ee05c481744cf899e467a3f3c4bd1ab11f6611181d2811f015404747ab8116023a326c42b1921142e34e856e869f01cc89783dc806b19346ec80351a690ab60e085290ca61a74156871a819b03340e28835137908d631b8282840b070430d859b11ae09dc315861b19fe081453f80170b36408428586c10ec206a42f38245118219d424a86e708f62c3c8fc81ef03fe27f499042058c56303c1a78235040a01d23c4cdc30f12109c2448fb28f13370c2138fbb147638a42458fb28f0b4dec7fe82b68c433134502411d8382047220fc593083d0fee2fe83fa855b1c5c15643518b221882197c351065d08de11b87888e9f022c44a453783f214da3a5c08b22ed1116315844485ef1d1c17b411980d60462059c14101651cf601380968d0b187c342468389d21a0a2e0c5c11f25001e02680068c231644308472d83821e12219c5bb0865149648690668a2314443d5440f8dd2149442e4227844e14042a5440983ca2282058c40f0162102238ec80d1d291bbe04583e28dbf0fac35acaf1067a29da0dbc1b7149a362c0d98dfc888b2bcc0828445040308041fbc6c707ed11162228af3020a1a4e34e83f686cf0a6c14c89fb0c0e2da435a86df04ee13a43f18b670d260d9c547950b0d522dac2768b6486cf13a43f18b6709f630745b58b650ece0d9c37381ed23821c7236fc7e316ce1d6c10e907b10ca22248d9829116551ad65b482990c0e030c342926120420a44595863720e62da44fd8b67043a4394274869383b612d454744af896212bc2e183b48d17045c80f892c8cbf1a7c2f186d0888713a422183a68cbb2be46168aff224e2b8a326c037008234b21d6c6470fba07c422c83ad166648bc16783b686e708748b083728b1f163c74a858b1ce5163e2c685991edd158e2b1875d0eb22e222b1cb510eaa2d4a24bc3cd0b16125a20fc41f01424cd42c785eb083e07a427a89f684ab05fc54e408783ba21c48ac8086847f34a42b18dc280df08fc12a927b00d601bc4e9455f94221ae4a14855e8c531d0485e8e4e8c4f270c558457189f615c22ffd0b705f917364b584f70e5913c68d187d90e91081e77e8ec51a7e3a8c77d82071de90bee2cc83cb181107ee17d811f03f50bee17d8097020a09e40e581c5129a1cf43a7944317750bee139827106f2123c02481fb011e01a404b913d03f609e4150826109e107ee2468fc7091e0124013808b044207ec04a8c6303b23d6c22388a500d231a44c182fb05324f744d541fb891a08840ec81fb0b9a17a604581048b9b3f1c0248095012e20bc0ce84f198d20af2155c6df05564782275c4eb164a13c458344eb89d625c22c1cb6b067e2d12193c19d0d120c9a1fdc28927d103de14e80f714310fde30d859b055a070448f857710790ab638a86270382186c145829d10d1022e3e1808a83e7070448940b7807a498c99a408b811602dc08f80270776395c7528d891e26048e2c692db0f961dec2c1411d93363de2046cf15134a3622045c293011a022c9938237016e047c091802700e61b4422288d921120f6424784830912246c4db83a71e2102de14c81c1016d03de5778aed15ce08648d540b7860a009c3688e9d211203dc091811f052602340459327023a0c1c44694a5166220dc01783f703e6120c4db848f123609e472f80b70666110c1d382ad0b990fde182802721123a741838837011a022c091811d111a00bc14986d124aa1a5c24483d900e6228c72f83f6855b2e848b88c5e83e7229422380b481ef17a4314861d03820fec1828123023a022c04681f3060e223407b82ad051503de01380f70da117a613983fb060a009c2f485ff0b421b422ffc1c1011a0c1408f829d24d617fc18345e983820c1430d86270ec20a2a1fdc1c105260c14013829d226615ac2ba85e907f618b22f4c29300e6009c46c42f78e6e0bdc2dc45c78eda0c3c4bf433194f20cf41988a7c8b6f0704329436981760da22dac99525ba127a2c4c10d1165160608688bb00aa22ca2bec5f70e85150e2dd83d10bcd149e01383d52835142e331841a878f04149e741fd8b1a31141e381fc892f4194004858888e71894061443f98ee422c5d24411886e303a200c42f1fe5032604f8fdd0f3a220c92d80c90676526a1f5c343067e299a089c1131195006e00d832d0a4a))) (q (q (ReplayFast.packedGroup 6 0xba60028ced080e009c005803f121a32e467983bd05d2337c35b911708fe25242108cf6880f101c0058005197233cc6768bbd0b2223dc3bb880f111e495c2108bff090233da203c00b080e32fc1e28bb4880f0f041de8bc485d314cc2988591082e1ccc001881b0732203c97d4275807e09dc68840a592ba2432005c90d12ba00166798005197224342d2800b05d2210440e8843105200fc5ff814f177a0294217840124d20eec93a8cfc814b243401f848919ee14cc66f80a52586319413a8d0085d30014489400b800a51344898bfe800b14cc297853119e60ef4174846908ce001400542e98a6614c44208781103a20541cb83990aa6314a005c00b0aae307c1cc40d18a9e1cdc203403f921a00fc5ff848d194a33dc068837b12362f7c297852d03720ba201fc90d007e33b423f8bdf01a20dec297852d123633dc0da82e990b613fa01fcbdf01a200fc486944d0f02205444f8d010b42141438b894d0832337ca53866319fa0ba4679450581a25134421885906f62f7c297852d1236513c67b40d197be243465c848f01a2104c5ff890d0a5e14b4244848319ee32ec67640d181a232e42828cf3121a16941dd9267177a0f3c67e450599722f7c282890d09122464486848f17fe33dc68081b5084e14bc29684ff121a259442b4919885a17e43318cfe8a0b32e45ef890d091e2ffc66f8489124a33da203c73505e503464898bdf121a14bc2968cb917fe25ac4b78cf7036a034454a8505152503465ef8cf7036a2434299852f080e03442828aa281a32f7c67b81b5121a14bc29880d10a0a2a9a203c1b5121a1694299852f0a6214b4552891915562aa41d0840692d725ac4b78cf692bf257c5de496f891224324b5c4e903b5259641f944d12b9257ea2b895d890633b2489c90d091e32e20cad275032a2f2a33cc487121904c633c813118f90ba61e482e8877f0efc4898a4492af17dc1f8414f8a6214b40bd83c5029e065629985310329254601c80431745216e42d8815129b262461549498a5e14c42968b7f16f50e7e2998531073d249605085330a5e1074a258924904f14cc2988827103620744078c5307312496297852d083a513a48dcbdf19ee108c65c4913a02249d2486cd0518560b7c65248fd877e49d247bc5330a6201741e083988e67105ca2942a7854e1b6439948ef860a0de2475cd41278234ba474c271192e074a2efc8a50bbe10520c3c07d042a218c43287b11faa061c0f3826e91bf16a417848d58eaa45b2438c23520ae21c2466c593222208f245bc15f162d21fe0a68e0490eb36042128eb2819b2a84066485d95422172278caa109e10d4e550835290932a846b44847954229ea39dcaa10e750e5655083948bbf2a842ef424f9542093a003caa1000d20be550899c89972a84265429795420a5a1d5caa10755208e55088488f832a843e047ff954231523cbcaa11afd17ee55085fa8ea32a84523474995422ab23a3caa1186d1d0e5508b968e472a8454c471995422d82364caa113091a6e55089bc8cf72a844af4675954225322ebcaa10bad1886550869a8c3f2a8438c40a9954202a22b1caa111d5143e550867a88e32a844234457954220ba22acaa11045114e550879688872a843a843f395421d221f8caa10e850d76550867484132a841044323820a09e2190c87f2186022c9fa42f5879e4bfa179d20d08de4f92165c06917710abe55082390ffd0a264018af284df08548b941e580e64f54a324133843618d4079813311950446088936e820f4094083829d0536041433186230c4a0a7404b849f06da04de9ef8aff15e613dc57d410784ee0a74082861f0c4a40840ed80ff891211c2059c29d020902be4a893aa806304e417b85650d9208e4138828910ea041c2fe83fb00624fcc028891f08ae02bc0f7815509161b92018caa102720bdc2b2810707f6112413986c7272a1b24144887504e203fc05981e503da07bc1b183bb05420c4408688f7220a4a941018b8b09862704018813708a6478c46684410a52110c1f88f3a81ff04e417b8565020e0fec364828910ea08e407f824508ae02bc0f780b2815f2a842fe826f015e2522137caa103da0d8c15082af11ee2d0c13740ff9542104c13986c7020e4e5409c82f70aca0fec364828904e2319c7e6832105ea171c15088f701fe30c20f2caa104e61b1c083939502720bdc2b283fb0bfa18bc364828904e2095c11c83050166082c0f681ef06c60a8447b9105254a2d0c9ba82af123e2e4c4668a3f0e8e07941f984810f0a0b3c16541e597262cac5b58a41168a158c54786fb06ba079428740b382720bdc2b2810707f61b2414488750166114c22a83db015e09147e6410795421b243a888490dd2041a057c2f505e64c440574107954204e417b862110921c8c19140b395421b24144887504e204e417b8565047217f41fd907105420c3c0ee8fcd01660914083845711be22da466c13905ee1b1c6cd88cd0acb2a843308564919b365c3648d710b2e04e414488751a4a00dc11e87d1102e4a1c6c6854300a2363c1e2805d116604340aa82a128f2122c1b180b303b10a2655082610512212243acaa1004e026c84f8a2d06c602cc3cb47479cda4a64795445788ae040c02883da8cbb1a1431645259366497c15f43df87be12cc256847d090a1492325cd9d156913ce550866309e6) (ReplayFast.packedGroup 6 0x1b4c41b86af27ba04aa0dbc6d10912123c59c91171af2267c53593dd036d068e0d1829d020a168c7f990210346041c53580ff0969068e303831d046e068c19882a108ba279c5848ae51602181445e4331863a0414303829106ce41cc4f38b09157e2c1c10e8499097a287211bc5a3063a0414810827703820bfc102861b14d608dc3b384b50e2e2e0211bc2ff14d6186c18e8105040a168c8108277038209cc30382a1066208dc03a8cb486631ae425a84e90a2e2c245728b07119e2c0218ec277038209cc2d1810d05321114933902122424b7c18e8f79040a0cc4031431d8b460e3c009926719824e945f681a3063a27145a683b50662277447c4445877611142d1808b22422fb431685f7138a4e94086866b08e20fc416a466b993a018a32ec5970b263ef2300c60d11a902be08f80ae8bff0b5c1688e0488ab122c22a45fd82c243222f4c257117d170e098886a8b67229493584148b2b17f430084428aab1a5c15740b38166030a226c63526a61132134c269065112ee25d8045007a368226bc6ad0bb235ea25dc4d71ce5117e245943088b74c94321864711e90d761ae90890f821b3a208c48b1e85061e25e8187260d0f5e25d87b287a7265c57941238ac6197204ac35900fa2bec4878afe80c7364c7338f45278a3aea010c3d30f86025c0108489091e018c0ed8095070e3d1c2aa8d931e86109c5354063823e018c1c3809680c70f4c0108489009602bc88b82ff10ba067c0858f4280430f4c025865107ae008404d8953213e0d8c33d8387038a49ea010c65107ae207c434806300423a9c7a08e671e8a3cc46c983c302450f5e3e183d380c60084368848f0b2a3812031c06307a6022c1eb804b038207a40f881f90cf507a622d8a4b08bd018e0258063038233746098a4b131d018e0258062812b012c2f48c7b03d2018e031809483d300842f48c0f0826104463d926104e63d1479a8e671d7616342f98d931e864b6c0f487c9096a206c2428b2d1e7d155624485548b2b399c16b8ef8858338149d182d7058239122c2c48f05a915c61e7884a812302443f582808aaf1eac04a4111a6de04444d14555891e12d2200c70d0801154e7a0854f9f620b7c748454b9ab60f3c7d94455820a09dc22a8473070e11560459121053209cc14e8bed2956030c2d181a30cde271488e947f074e0ccc7a1439583821b3438a871108aa166c0e08717072914ce0b0922a80171a74005453191764ed2297c17b11d514b640b92868a0312242a5435b946e294c1ad8a4e81a3140406842a995e60aa450e4505a1021152275c30711ad12de52b84b714b9137e0bc817b1e3111a608f867488b31bec5be43039ab60c0c7d9410b89d62c140858b20846308c48f34395971a0e52219c76b220a0412027cbf3009e167ca3684590fba10cc0e0846889833d1c25fc6fb1e8511a6375810288b351b422c41d583f207520b1ca1f1436284c51082cf02c62852127c719033e093a233ca29144e183450e4435843a1a2a20ccd671c1a10947154185807606d40c2440788321a6463c44018e260d721fec22323e5001635e85fb00090fd680083b90b8617fa1f7cfb50dfa3eda036c29d0bca025c182806c87db15ac2b687ae87ab0a740828764877f172c1f041ab9d0e24b2062c10d03560312085c4f7163901ae035810a873f3dac2328e90873310847494185830a1e649374397930215c44ff84ef14010e0e1fe84de86fb1654805433786fa299c19b8ad686fb0cf42d942e98b3a11542f342a79fae48aa13ac0f106e507ae13d82ed1185000e00182a682d7000c0b5419580061fea0a7c0030d6504c600194c6814b000c8cc409180061efa047c00303d501a600187868087000c3d6403f80061f1a006c0bb0631002e4ec8cb2800b16742878584800733cc00680050086000c1e585310a5a05ec260884f102a0e0c2c8800b007e09dc61e40038016000c5d3400b80062ef4002800d079605ec0054003800601a429c803e8007000c666400d8006333465c8005121a00341dd83d312bd0036486803f091233dc2d2853324c210040528d0119be3f7c961400597fe244c4868005090e2ffa002cbff011e0f2c6159251101e20fc40d890d000a167401f804d000614cc2978531038233b4666846908ce04c42dd800d0ac219ac63f853707ea1614634944519bd00160028cfc811f001467e8bbd000a02440018ccd07aa023a048cbbd004e33f2047cbbd000602440348ccc801714c4296884d24a100161e492991855000e1c880050016000c04782751a1606543bb880f029e2f0444e8d0e829f19e413a808f12a2000c00583911a1606543bb880f0706162c68d8c0b029e2f2a13ac003000a243413a82e91a1e121c60542e9811e0ba41de88fd1042213c298852d097d0ba613a8005121a34242438c0484eb023c0018275077e346a13ac08f00060efc61d808f077e0ef4001803f24a2203c3bb839f1a1a315a047c00b1971000e13a80030826002c01f85330a6232e46798d010b220ef42038047004e0df44078777011e0e62001c413001600fc299852f0a6210d465c8cf319be0ef400185550aa60fb44228396800714cc29785310006209c1cc800907dd09d648682e904ea19fc68086630833106427f81c1118d1066a558bed083113fe38683f08833231c2ce89570b0909d6174800504e9)) (q (ReplayFast.packedGroup 6 0x226484290c1101213b44338b1f243a4cf4513930709722bf458c891f23c60c4410742f7861a289a0ebc1f3164e04bc89d8b2283a719145c6864911e9062e0f98b2701ba27c40978b23043a2c241da886510d63f54405818b14ea03040e9912d15dd074e06e89f105221294563418b83162bbc06e89f1025e2c8c10e81f3164e2c241da886b101607cc5939223144d062e06e89f1025e2c8c10e81f3164e2c241da88651faa217c419886b0eae1db41118a2728f22f0c1488ad3060a2b1c1a591d902ba03c40218afd03be062c05d81d903a614340a48481163e25b48cd8b1903ae2c4a0f9c1f30c5614620f9cb090266037417b81f3012e0d6c6ad42f7825e2c8c34e80dd0382289c17b856f15fa025c1ad87e685ef14841a986cd0d0a07a630d8762825f04bc099854d161104be097911714e904be2a6943b164e41cc09781e9163d04be06e89f116120304577812f164d07a606e8b0920e62bbc4f881e915be471c15041e98182250a06ec2f727fa20f4591833101ba3c3c25c8b190d5e48fc0f44331861a20f20f4c1e9164d0bde14c8aee83d307a405982f7026613ec584840314e90bde19f917083d32bf425e830d1e1d037617b830527fa2c8c863880908124ff459180b306ae026c0e080dd03d229d41988b2688132c8c58483f7826622a217bd3fd15fa20f459184bd060a51045914201a66a31147dc41258026007412388e281f70414059c0fb0e960494045829d0166123c13b8a070382068c07d83e1091220bca3d82f707ee3d0a059c0fb01661b42092c0fb0ddd02ce059820108aa049432843f784ee0a6489091d30665049607d808b07c204940e0870d0e2603ec3108478824b03ec14e86bf0d8a1d2c09140fb81f60fdc07d829d0ace132a07dc0fb03821ce42fa828a81f710242798409052603ec06f8437011644849da859b04e61dc42ee8375138a23ca07dc29d0d26166c20494a701160704139862d18f217dc219841d0442036c50393b52242049422b80fb14b51076156847722f6245a204c40912ae0b520e7c0db039d10260e084090bba23d2204c693053a112c2cd82c3070e1d3c24885bb266d10160bd8bce87ab192c640420f8d5e2e148a841d78d5e4d0a055c3430155057e10780c10c0104ce17882eb09d20c2c11482f1061604cc27b841309d2042c477819f0446075c0af84130d52001c202882b04ee3c020afc3390d5251f456e415782ae057c4378b1686170c2c09984f7115e0bc417b841302161024576875913de509c40487a910760a54562918910aa10745948a25162201f41ea8afa88132bb43ac89ef0436253c4a5841310562c8c4579427117a4f6c4038b110e5618c4319863711121bd456286550d1a1a3c34885cb23ca24c41dd921b0abe09cc7a3430ba22e0bc2099c2f1222e0bc4209810b09d20bdc099830b064b088c0cf86a9000e075a185c133033e088c99e86a92082075c8d282710e6a45ec2718487122d04ce4f98b2515e204cc5938325061628a45928c21097a478c57f83110e090c96514830d15e10c2e10e875f231d04ce5148b2515e227cc099830d0aa104ce5788b25184212f423791e30d5e2bfc185934302662c5217bc4130d4e042c19282f185e208dc25342f1a87613a436a8a70847744b497e911a84131424a3b41e98a42194c603416f8ce6476c14040ab8eae102490940a782720bdc11d4007838207440e281cb009a469400380ab01b60c4406684a3014e0822081c4c11e91034e30a8bf505be2772066c76904ee258c93f40ab800e1b04188804d039607448d281c1038a03340698151106a290c104856511da0a82035d47900d5001e0e5800703a24694a3c876d01564c942dc8744815751e403580070e8901ae0188688800f072c0e2846903a246945ac81c1009a123c243806b041251e43b6869d0d2e1a7c36386bf1f920f8c0558a5b000e1b2413886c7038207a424f83e30d7e150408184d70b92030c3a08a550c5210f42144103838223d433882f08157070400e80ad015605bc2708af70a8212b44a390810e45029e069883480d7072c0e28469091e0704053800709860f6c02681d1234a2314476810300d6121c5ac94790eda1b1c35f8fc905e2172413887410a82039c214d0bd08510bc635f869f03821d2447a85250bf604ac2a0843d0851090e12182f08cc3204442345738de226d2227c343089d0fb62b983ec8c83164c804450b8382142a134c6f104d118162f2873c87f719841fd4537809a14da11dc23b0e7516d61dd85b48bbf0704597428b8cbe0a2a292c2391091137e25a85df14d512764e780c11405116649d8641111602ec82a918304f1114e65e93da888b13dc9bf43b58eae1d321adca2713e201f457e433190ce4812192c19f09d251fa18ec4530aad0bce12b8772846f13a4a18412b8aea17ec4fa40b5816a49a42c281b6816b02d43b686d30da24224a5f86ad0b4a123c29282bf03422cf205ac0b50256395c2478df705ba3be2095c12b034626cc0a484850da20f442459413290a02d4a1a8f0f135e3c247868f111e2a127422c412b825649a454881b782222872095c6d10b4a123c2418b3924ce0e3c2448015003206dc095876d0da61abc0c481db151229aa095c6d10d3a1a34844812b0e6e02d47878df7031247f41798969074e29ac1928d4709be0d6a095ce9d2112) (ReplayFast.packedGroup 6 0xbe787802f26020f142478e551dea0b746fb402fa7fa037c78782cf011252140fb81ef090e11fc5d58b93090600ba05cc1c1005a0a84029859d0bba1bb40d083f1167a0ca4195827107f607b41ab4053805a1af436186c70b3a475c02983bb0bba4d2434082af123e158c2fd80d70542009c9fe85c501ca1bb48e9921f22f607dc1ba904704f2015406f82ad0d3a1b7c1d380b881cb1e5c2e081650601035e35e86c70d86035c381830081af1af436186c70b8241040f691d2817308fc6a540538d7a1b1c2ce8961060205940b481ef0e7a1b0c8eb802d208214c4150402f938e17bc1b68efe805b1af4363859d005a02e4017896111460c040ff828f04c226e2017c59d0d8e00b405c83f10d7a049413d82ed0bba081409f8539052200bc09b88f100a612242479431022201c477c8f430b9a317a029c59d0d8e00b402980b983d60a344d34053805a04fc36386bd024a09ec17685dd00a6035c1f886c7026e14e4a0680b881af04243ee402f8d8e1af409282910526177413d82ed0d86039407380d711c600bc08c888d0cb608aa09fc02d0d7a1b1c07d813f05fa0a342eb8278827f03ec34082af04f1014e13d82ed0d7a1b0c363859d000a17ec146813e805b09ec17686c706e600b437681d307e100b61b985dd0b3a00b4a01921b00a61af436186c707f60d72029c6c7052631d413d82ed03ae0c8a016c59d0d7a09ec17683730bba081414986c30522014c14685d704a615fc1f8850f003e23c415d847b04a61e3436383bb060e3c3c6a181471bee05ec0388efb1dea00b4762414784060544191405386e61b1c07d82910b3a1af413d82ed0bba0814361855511ea074c183925f0d7219c42fd8f0f1a8607fc0db8a2b071e014c47688d680a703ec1488df7028e05ec1c58053143a01c477b438f89060f6a0dbc6bd0d8e022425883d108fe121c158843d036d0dce36382910b3a179c4b081a906e6098414781f103fe2c3c1838f0f245e0b3a1b9c6c70b3a25844dc86c705790b066fb817b00e20b021b2c13327bd0c0e2f0871e847f3bfc7a78f55116a39aa102c69503d60fca0ddc29b01350696079837280db01b462c41859f96357a0c1c12d030904de3769088824f043c0dd410581e2219c3d4922b02fe045a07fc4f91ff103de10e8547034a060a065c219097a4f32061c127189222ac25b897b019501d67488d351bb23a6474a85711c75018e7b78ea92106353a014cdd91ace38a49e28de4803300a43b5801900c615341d5907300e9018e14d866300521dbc311809b0a92431403180291aee1b7c244848d27624bd47024029805200640828952805300a409b80ff01ee00640828a330186123c24481a3096a076c09983b70a9629a209bc02901fe006406181050b464084328410793aa27bc27d89f2805303fc06e8019060a181c07d840900522bec4f2820515ea087431a829127b22b8a014c0f7026e11cc21d823f086e0c0c30e862b0b4600640e0830513ba06e40148365080e041a014c62b085a10dc07f801900ea1a0c2478028826f0e4407d80ff0032181c06e8409026e181c00c80ff01ee03741c8861d0c5611cc21d84370b46070420e843305420d942038429071e12d2219c62b087610dc07f80dd07220064303829100ea123c25a81db085329dc4ea87550ea51076204801913d22c4407f80dd0eb60c140c38a1e881303ec239843b085a10dc07f801908ba0814315861d0b4603fc07b80dd0032070418282a106620d942038b81188e123c3ad84b51406061c4ea440783b60e3e2478b80840b03743038afb13ca2af4315863715fe543c27682a1185a144457c413795f6279457a875b0ea5048e7d9830318ee3e22083ca771406275453986f9030d03fe31286230d0a006408280f7060a09cc0838097026e14a48bd80ff0246399c79193b1253103fe07b830500321a1407f8137820a025c083827704e6189431181370346408425a8133012e356c6e08baf093904de14d81e9024645ec1d38b63026d07a67338f2329d24ec49e0412385360cca07bc663003204143638075061e4f4422180c308e203dc374844b0ca21d140288a0c81ef006408286c7048a2a0a031c10500330064059829901360a74061843714664484923862b082609cc08680f70dbe018a07bc0b30532048c00c809b053a030c21b8a332242491c9b48293276a10b434283050c0e172c20d8bb30d0e2a2c06e889b059e224c07b401981660a740618019040a330200cc0b30d0a0a74061838f003207a414e80b30d0a030c810838f00322fb43a486508247447414e80c3086e145c3c5876b02450ff64df8b4b09b624121dac34310fd002e3b0800b279e4f4435684ff0d9d002e0e086cd00150d6e2c385d286af022c8384353a27629aa198cd491e8a0bde1e78f40841f10b40d142098cc6101a0f9d2f3111d075e0e988da838703cc31a84348317088c1fe80071eb504be1c3820881bb07cc593812f1646062c0eb8aef01ba29d4291851101ce088c8ca8fc71ca22c7ca3c8adf0cc213b456983391da503760eb8aef031607cc593812f164603744f881ad09f64814430886520a23f5410787b715be0a445638a27291203c40e18e05163e1424a3a847504de28f2107c1f306862c9a0d3c0bb034d075e1ab818b025e2c8c0f98b270eae03744f8821d0382075c53a833f05ee)))) (q (q (q (ReplayFast.packedGroup 6 0x4961718d60821300141f040a1809604aa031c1191ee2042475e8e7304e23c8c6d093350f921f5405080630522051a050c1091d7a3c8c13881191ce602844528135024902867398f230af2042475e811904e202842238f231ce604d62468a84814304647b88e7302123af41388da1266a1f443cf87c9107e3c8c09b8f6f01423d7c8cf84c5026a320c29581b9027e3db44fb84cf0ac211b47b4413582123af40508f5f25260c4c8cf81191ee239cc1388da1266a1f344418f23045e05443098559026a06e45858abf04b217f45834135821a04647b88e7302123af41388da1266a1f3c3fe8f23026a502c1a2415182123af40508f5f233e04647b88f230e023db409f850d14d504fe1a18f22814304647b88e7302123af41388da1266a1f3444187d10f3e3c8c2f5841f0142403c7b694a11ee612347064063826e04240318ebc826b39cc09b8f6f026a353c327858f02123af462281fd0f963d643bd94631d52127ca4e41358c9e042475e813f121209c409a41479ce60b4404d8f04827f193c0848ebd04e204d41338119026e04fc0848ebd04e212ec73981371ede36a43e5877b0c9e368408c829d1ee2163ca4f855b028b32ac2e8413f88261da43eb413582323dc47af85eb1ce63684822949e80c709ec1428062823304241398ebc82133c8c0848f7100323c141688e72821339cc79181190212353c2f4811f024a001c861411985a23c12084c1251e4639cc08c85ed026a3dcc0028f6f188a1f243ef87d504b609ec0848ea918de0b9c7e482c51db104de0028f73026b39cc16f8f22824b2d247394119824a3dcc739811905b23c12095c0670aad046608c82f31b4204ac054c139015104ae70681251ee60b84791412582320c4c7398593000a31a43408f6f1c1a01040928f0525ae0ae415a8ea9002e007c173823d0f921f5463785571a9d04967398119062631a416b8e0c82333b6418a8f2282133dcc0028f6f1ce601cc94b8f58820b027c3f2825c8203278c3de8ae281cb43dc41c90c881af0cfc51440c389fa114a05cc42523bd02c6936937b0565014e74c8e5705b63762027c053061e013c002802f0202013c00293208153001c9a0404f800a013a046cd491a6a01ae16f8d60809f1d143b681c1009e0de4820820303da07bc035829123a644bc145837507f901ae8fd88230afa0dd2027c13900d64d0400c803104f100be02786c7005e1942027c02f000a26ca017c48b00a20a64029802f0a6e001c101815506ee04d41c3804f05220d8c05440538eda00145c685c7137d00be114805100321b1c13c84850b2a00c414d829106c61b942a1861f290a07e4143872d059e10e2016c263130d007600e80150aad001600286c71141001601680b1000a014c36387e3061100b62e5859d005a1b1c00287e30d86410410581f1005e09142f385bb03de2c3c0e080dd059e4f34640889a805f00bc05886c3000a1b1c82081f104161f8c01683790532070435e85cb01720a2c2fd80c301ba035c0bf808c81af226c49692ad1122041c08281c31581023644d93cc805f1b1c0e086c3011a0a2c0168053000a1b1c3f1802f011a035c361904103e207042ce85e7048a16ec64040d783821b0c3a8891f02c5023636180050d8e41040f881ed0fc600b41bc82990d7a16742e585750bf6474c061923f038202342748bac8187190c3ee402f8d860014363904103de07b410587e3005a0de414c81c10d7a16742e58b0f096612c42f383c7074219fc48f91d31aca13c4274802f01b902c636386c3000a41040f787e30b3a02c42f38b0f0d8e0b3c78740b18d8e3c3c3618005208207c40f781ed0fc600b41bc82990382014c7c986bd0b3a172c2ee80fb0aaa1a5c34e828b23a6497c0588df72186121c246820304f204ac25880bb06ee0f541dc8207041a15a429f8a0b072e189c4b683e7161902c602986c7000a0704361904103da0a2c8e9925f01620b1c16e8e4281631b1c77c408d842600bc5078a5f0f6e28c2017c1452559001601682a100a61af436186c70b3a00bc04693fd000a06a42f382e9048a16ec36b80b10c0e10045db84a126d21a3491383070666030c78740b18b3a00b402982a1005e023400285e70b761b0c0138f930d8e02c405c85050942120c4dc84ea81731af4363923e81631b0c017808d005a0a8406f859d000a179c1748441088e134c3878504800b037c0e080270d86177407d838708820f6c2df8004811b00bc0e0802d0542009c0298f930d8e023405888e701720f44244848324be0c1c0e788d6817300b415080b1011a070436185dd0e820014473802f00a63e4c18380fb004e04343638f0f1a860ac406b40b18d7a1b1c91f86c7005a0a8401380b11a863c3c017805324be02e424782c0817300b40298f93054200bc04680b10d8e009c6a18f0f01f6043405c80d7993a3a8c77982fb1ca502e61f880270d8e0f6c2df82b08163014c183408d80a60c1c36182e900a600b4150802f0b3a179c0468f93004e16ec3638d4301ae3c3c37382090d7a26e48a58227244e081c7808189090611fc26c8ca0811b1af436186c7247e1412017c1c1005a0a8401380530d7a1b0c363859d017206a42f382e91936091481185bb0dd20c1c6a1802f0412035c04681c101620ac42c18ef8811b0824363859d24a602d4058808c81af1b1c78783c51e11) (ReplayFast.packedGroup 6 0x9cc01480b50dee02846d440b59aea3a4c74481831d1e120c4d940a18092009c0078001028e018c032827300a210b400c84370dee1f243e8881b0f3e03146e08db31b0649c42638dbd09061b42032c051004e0124031800f0002051c08680651b8a3a5c7dc8e2b190616340da89ad1f6a10ac7cd406580a2009c0248063001e0434050842b00ca370c74a89011f31019602480630002012c032804900c6000402580b5009200040a380630b0e0144050842b001e04344d68c831c3206cc79a40a1804e01240078001028e043405980a11b82070c74940a180020124031804b0312019614c89530142155c0328e56831300040248147001e009c059810d0312359c0e1c4b5190506260008049028e003c01380b30002051c03186f71b521f443cf810d1162012c05ac29912a602842ab8d8900cb01940f040b3821a370c74a8fb3136238a2028c00f0092018c00089530169003e0248001028e018c20980510166499c2d2800f08fa062463584270cc9062600080630826303c007847d02663ed208fcd751d2e109c749400f80c6104c00092670b4a303c934811f1d2a3a5c7488e991d1e003c092cc131d01047e03184130002303c93385a524d2051c08f8e2b1c4a38a47168e23001e304c709411f80020b8c16b89531e2d02ce02480630002051c6968d350266019e6ad84890249014602480630002104c0a38b39023e34b40928d3480930144024811f0826009c1bd8001053a12ec149895300ce411420a8c11166e0e549f58bed079244cc6708ca280cf000497489530526104c03380b30bf2482c9f78413004e0a746838413053a15ac323874717d902ce1bd8d1310ea141c3e5877b06f6009ca5a9245167d019e033904703ca4a32035c1cd1d2101260288049004e00044a986d080930144000895300d601242ab81fb040501ae08f8027021a28d42328d751d2a37640d980c70f4220644be40519a6a011402880db01be01ac6af80b314d60a641388d491a7617b45728341119902ce0358185011a34d46a4848d05ba34b2035c27700a334d402880191a860b446a44051811a00146948d3506f6357c24f80928003014404583bb1a6a000494c80628003022c028800101be356405983e11a6a35240e081210236036c1628d3d0ffe22ec1d4806b091214046ad82f1160501ae0358d488167022c0288d351a920014035405d80c63a5c7338e9913ae09aa028c0b300a2018c0e1829301160f8c3b880050312399c74c82e100ba37620c4c3bb021a302475382df1d6904de0868e3b18463a52096c10d1d2618fc7c4405d8002036c06c811b0242187a028c2930002033c06c805100ba37641bd800101be123c0aa8137161604cc2458e9280bb000406c80cf00a201740e7829d0002037c50e846702660a648758a19144a22a4169917080bb02cc74b405181660eec086805100ba22cc3c8865d0b260b5c7dc86c71e29017604580b30776043402a805d00b604b408484051d5d014604580b3077604340288c09116601540968de10e52123c75082cd1d6904b6039912f07c104267c680731d65014632e8593091e38aa000c08b01660eec086829300a204b40008e2b1a5a164c60488b31bc201740398e12800304b40c4808b00a200d414980b307760a7408681090a8601cc0eb81d30fa21e54041800100b605ec75741d781160a4c084807303120a742a1812d00a200d41dd8d5d19c234e2084c12d0116075c17181091ac1075e05983bb021a075c32e88b300ba0b8c7c741d7811604220e9c23d040226ea096c1890116014401a82930166043474b8d751a6a37640e9878f0f261e7486d88b11d123a4c215847d1d1e0dc409680751d020174a4b8e410472193430b812b0d02169467a4075853a150c039848900e9074e0458d350776043400081cf82f63a420c4c08b00a200d414980b3077604340318189039e0e0440c87a103a635d46ec80c70366399a0e9c29300a2073c03183bb2781073e04580b31a26074c20c807305c60f7400294b680a302cc04580510312018c14993b52242073c1a781d301160eec08693c11a6a4bbc71d41d38166022c0c48063077604346899033181221d20e7c45704050146045837b02aa00bc247837b0382014414c81370dbe176c11081391321070e1bd906f0b22162c0028fb8836f0a649fe8bc68353147401140c38682030a0d0c4c527fe0fe42778a76831341bc0028e7882d335e4358800524790596306845281ef01f407b413780c6051c07d8136805f03ec01740378b0e3f94151402f8a1600bc7a283bb0042352473380371e8e34742ad88cd02661042017cf471cce164c0108d490776172c1e885e5005e3d04798805d0b122bc406e89f30542095490d92ab162905560aa814700c603ec0b2848f02a212fc7a441659e8e123c0a841558916018a0a3c063014f161422f8019091e01440538a7f091614640aa85531e923d1c7a186fb028d029e22f8019014e123c64a871b091605540108d491cce3d047a288c11d4d05562a7814702a31bfc1f74147964a2bfc25e8a2881a7153453f40a7828e12142648a110032123c245872110d2029c116886d12ce1bfc0698afe814f051c00c848f24fe1da42ec859f0352029c3a24147891e1b445c69413045a0a543b488b8827f161c74b413789161c8209ac00505a904ae74c86671ccd)) (q (ReplayFast.packedGroup 6 0x1f2c7dc807fa9be042203ac2df005a015444a8f4680631944018874480af18140dd805680d73a4403583c3024901862d391332551016e2c6813e80af00b40be405580aa364c6ba805705a2016c6c440579a5236fc02b83cb253235d202dc0570d8e0dec6ba89531b26022c5a082dd1acd015e6ba80571ace0b746c940579b42123c02acdc71b260b7c6ba4053833e21bc8f881ef22d501461a68090809743fc7f1404985ea35541e18d5c805b186400c81c10d7500a60e0853a804f009c00c82be804f123c00c82c2802b009400a802c802305640ad8782801f0644047400980960c72000c029002213a4004800f004e0a4c14c80010092018c9fe805107960b3c9ef94a5215d0146002829d171a4ff403180dd09d2172c028946508362cfc1cf4051913606ac57d8ac516222bb41e0824b01f101260148001001e01dc013829d001215ec64d800505264ed42a1859f27e62394a32923d045a0dd41bd81470a86044404481628053003c03b8027053a004427480010012001414c93b5060a4ff49ef802906f6150c0a3808917ea0b3c41840298002003c03b8027002213a414c830527fa4f7c00c806325e60f2c59f846480230434000800f00ee009c9da82990012172c002829d01ba00442a1822d0b3e4fcca328293113601245d985a706f6051c5ad8eab005201540288d7500a6376202acdc71c5a014e0da8a671406085c0bc846080a3165c171810d0002003c03b8027276a0a6400485cb000a0a7406e80110a8608b49f994650526226c024837b028e359c25a9202805337047498fb71d6200a471340499d560dec0a381331d263e247db8eb11c4e02242cb899900fe05e40bb846107250046007802700120014000829d00c600444528133083641a40964011801e009c7f080630012001408680491aea3a4c74c837d10321e8450480c68013003c03b802705260a64000829d021a0024031858f002201446e18e951f66108c90181b903d101462c78063079a03745718abd0eba01446ba8e93152e125a028c063079a1e4460493c100ae229430387e8802300242c78063001e009c1498001021a004402883cd157a014c985879118124f0402a8875021240e40f2940715e9014e0318d751d2e4b8424b40518022009c00494b51d2a0126232806280230024031800f05260a64000860700320e5402483cd0021012614e80dd14362b8c55e8217122a1c22008ce951e260b447a2400980020124004837b028e12245284009801e00040248009002231143e887950b1a0434985829300a6042402d8faf10a60142029c01909121b42008c37b028e3a5c00c848900a50026024800106f6051c0078077004e0a4c2c3800900a201846ba847d1d1e01d474080111d2101862c3800908260144007829d01ba01241498299000204340308ae3157a0f4c16b88b318120bfc02b887114d101861e782e309123ec2028c00106f6051c007810d1bb24c2c70994611bc238941e78c088013003c03b800106f6051c01a8027021a01446ec8d67188a02dc3e880090f2a020c1e78e2480a3003c013810d00a235d4622930b0fa236b43ca94611b02016c4298dbe80a30124274800f00020a64028806114362bcc0bc851527bd0186007805d879e3a42028c587001e04346228c83135a02dc3e881b300121e5442981b708563cd2024c00f004e0dec0008147021a012400c805100ba37047498e2704024c2c3e88f890f2a5184758805b10a63eaa02ec001001e01dc013837b0092051c00c805102662d6c9da810d223a01747488dbf1ada389202ec2cf079e02248fe84ab241a225a028cfb31f7204cc0594049801e009c000837b028e01dc5ad84b50222280a013c02701be003c0008293009201cc028805d026e018a02ecb39014e04aa028c02701be003c03b800124a64bcc007800101be494c0318039053a326c002802704ee3a5c73382710532033c06d80508093009c13b8e971cce09c414c80df019e036c007807700020a740249253000a326c0318d3100720146579805d07320fa42ae871b04a101260138e6704e20a6406d80d9001e01dc000871d00922e4c5cc811d1ef207dc07e40498002036c06f829904ee009c733800f00ee1c745408e9703820a4c06780d900a201240318b39172627445cc405182421a6c41a871880930dec1cc89d711a21352013c0df001e01dc000810d004e01247a2930b0b1a3cc4a308ea706623022024d25300c60dfc7a040278382036c00780010532046c0908271004e16340248b9917261604374832e80930f341e78147076d009e14e80dd0526036c000802714d22984501863701964ff45394027853a037414c8293004e18dc19e8aba804f0a7406e802711920a6419e93fd15d9009e06f80db00020a74535829305322afc06e8af315ca18dc19e80df01b629ac00782f717b9003e000804900c6003c06f8b3900a20232007c00f009200040a3810d004e34b469480611a6a320c032c1b31a910186024829d004e03746948001028e34b41498299001e018c0868d5d045a00142a1859f17664fcc69c8d611aaa169ca328061113634d4014c03b0b2e31cc4d691b72406465c0d98bdd15cd009e00780490002051c031810d004e01440328437003209cc2168029016a028416b8f12814300040248063028e003c0328051086e00642168027021a) (ReplayFast.packedGroup 6 0x382066c00104e9032e0e083de818f00041e340c580020d5205bc001104902d60008b408167070414b40af80022732056c0010e4902a60008668814f000415440a1800231d204dc1c10dd9025e0008b6c8127070448f4091838223ea046c1c111e9022e0e088f081130704469408380024c8a03fc001054101d600089ea80e700044ef406f8002279a036c00113c101ae00089d480cf00044f1406380022792030c00113dd017600089ce80b700044f94057800227b2026c50d0649011e0d08b2107f22c72022c6cf000a1b4a020ca03044a01c2007c349001d00e67d184e4806f123c9d8403582ba1a8c01f867705dd00c657d8ae3185a2e4c8b840218002025a003c0410ca200c401c8063009a0a74010802d000e17c40e880351d2e3ebc28387d1102e00dc9e08b8b077a149c7c64037805a018c0108413015e001482192871f7900d600381d1053a17c401c8063004200b401a8413082e4e444eb80af0a0e00146ab87d10a5a3e7201ac03900c61644003829d0be2013432780350bd60d444428887102e1f4c2838045006e018a022c0630042193c2938beb16e900d60108e891f2a4f0487383bd1aae149c7c040078072018c0268035004200b43278e931f6a3eac28387cd11060d447cb80ad000e4f0487383bd1ab6149c7c44007809a00b414e841301d2001c036403980420dec2f28146806b008401681c109d204cc01a80630072051c0aa83030c7100e6010813500421b1c32840358042001416a813309d20084016864f0d8e06ec01a84651d2e34d401c8384808300140104031805a09e4010800500620b5201bc1f31a6900860168021006e3a5413c8f4505a20b741628f131c5202a4773403da2f6487c2944037805a00847dc8e9504e200dc1dd8082806f008474a827100ea3d140a382dd1c5100d60a88102805f02ec7fc4021852a017401e85cb0c9e008403a8063005e051c0aa83bb006d00be02e80210b96015c01e802f1a5a00d4712402f8042015401e802f084e017403a806300ae019c010805500ba00b402d92db0f961dec3278041079e01140358088808b172c02b80488083017401085cb010600f201ac3cf010500be02e802100aa00b402d807f25b61f2c3bd87cd1106015c01e864f293e40242ad8d3b0ba20f3c760402180fe017401e864f008200d42098021005e37943558d2c805f008401a80e70826172c14d807f00ba00f4327802f06f60232017c5cb005a018c0a3815518021ad40174021806a039c209829b008a01742e5829d00420dec02393c08043172c016806302aa300435a8020808b00d407384130082172c14d802d00fe017401e864f1bca381432088870fa61b7c2838c0100c500d602085cb053600b403f805d16de00d4057921f008a381416f8e2d00c2018c6008489193a0c2c71340618b96010401a80af008a0a741bd804707fd01160e581c508d100d603f8041008a172c016805d007a016c14e864f006a01841bd8507011a1f2c20b84210ef652742e885a700de3ab42f88eb0806b0174016805b0c9e00d4696823d03fa1f2c709877b076252746f0406180c600b4247927e808b01741dd8061008a051c01a406187760174016805b047a1f34441806100c6051c048406180ba00f42e5802d053a193c1bd8351011a29641e689450be20612020c5cb00c2010424f804100c64a6402e406f80e6411c0378122808300b402d805d008208f43e5877b0c9e052403f829b0f9a220c04584130baa02461dd8b390ca1022e2e5802d1802017401e805b16de0a74327808b0c82147c21783351d750186016805b00ba010411e87cb0ef60a743278091182601840a240918b96017414e80632532011e02383bb28362652046c5070f9a220c9e086411d85022e80686411d7d01fe138807f007a01742e5808280ff017402a8075005a172c02d92db0f961dec02b864f0776051c02483b1076e0f3c69c806b8b5a173a024c0491f0d0176035805500ae34d4019803d005a193c02e94af079a18442ad877e80bb015c69a805d00c6399c0168295007a016c327808b10f6220c03f89a10dfa122474c407f80d601fc016803d0c9e184c08f84890ca101fe016806b00fe344c245811e80ff00b414a803d00b6193c03f814702aa0eec30988810ef6022e63b949d1d0201cc71d407f9cce00b402b8d35007a016c32783cd111e204c44190070c263a6424689a080d7172c03f808b00d61c72045c08b00c6304c02e8d3481170eec2e5837b1e420b2c98b407f8b9601fc69a829b005a2fec046809b1cad01fe748807f1bb201dc01a817b005a016c327808b1c760ec421f8e8080ff00f42e582711c8217b414d802d052a02ec02d8bfb053a193c03f837b1802055457889f31592183c8c4808d1102537c18d407f807a09c472085ed005a0a743278063007218444eb85f1073100f60168e970b1a00b43278faf0122015414a8057007a357c1e78da903fa01fc3e540918b960332046c5cb060a4a72045c3cf02f60e32044c0731d5d020e0418054806f015499a87cb0ef61f34441803d006e1e243094083805a2fec327945d0ed218f431d93350f961dec2ea81c108d623d47dd407580ae015403a8083000a3584406802d01263ef2041c37b00ae0a5402a849f005a193c0418599005a193c96d80930f963ee40fa8f8c810716641c892db0126))) (q (q (ReplayFast.packedGroup 6 0x2bb483d886511120004533840f15e2183449d90e303522aec2e5868d192a4c3a000c0671432085406e813320f62184828875b03262cec06081bd02f2079c0bd80011e1d010e03380dd006a2b9450c82152876445c5788a67015e1d5430683eb23d500d601a803d8a9a2bb201ac03d15d2022401a403d81ba019c2098a19125e24cc25c922b0052218455d905104c2005c01e80a314cd00f650c844f00162bc201acae300ce002c57880dd0eb614f450c8021019a03dc18281490221007e1d0921b00a9000607c806704321d6c29e803500022e8400f81df1ff23f54099886500162b94578923309f62bac0298a66803f14f45d0806701e203cc01e4001806a019c03e80f900f201ec497893304320c143ad853d0286007c00080ed15ce0c440a593e70f061de4574887d103a010c2548da7073616bc5f340438e5e1a949e6835b21d100d6033810f01f201e403d892f12660864182875b01be48ac0a1885f10ca21ac01a87f51112172ca5d865517ce1cc431780430886178c2ee8129013616dc045810515ae13448a08aea81bf019c08780f904321d6c29e8ba10d5e037c18893e723c647e45738aeb0722413c8c285cb09da502457840df974218dc31a803d807a2aea01ac10f00fa03e403c807b125e24cc10e817b2456218c42f886510d61fc444480df0e5e1cc431a863300862b9c094809d006a1de49f3881d15d20e6c25440df829605ec915886511121d6c32b88630fe2217c05d80f9002e00d43589409029a2bc4533860d0e162b9201ed43315cd00d603c807b125e24cc10e830515960d2c01e810f00d202743c187db10fa00d4a5d80f517cd00d61a5807900f641543ad8187043a03f431b80df093208d401a85ed0b0e08c207ec0f501f900f603c807b0eb6061c10e801f007a03b43c187db10fa03d49e680fd8cae161c84188df0ba503d639786330485037e0cc922a816b148c18c40a1870e013c3b6917711b2022406f94bf016a02841d187430b720d7c134808c81d7037455c921515b5012603b8048807f03cc31a875d04360d1c4048801100e1ea441d88891fc61144a1e80790b56182c30491e50ba61b6443b803f0eee1a841ce40c1818203fa017c0f30eb600ba006c3e5001902267fd8ff707da0222071c1a70475027e31b872680b3099433840338f760644093800e80231d6c705886511123f5442f87f520aa21ac0c984ef043a0d3431b85b101e2040c11a907f094a24a48d98be900b216b404f80bf0b0e004401940d58d5e038c06a80e881cb1d6c0c3404b842e0d8440287b1122248da003c007009500e6003803881bb001c06e40d9800e119a069c007105502de00380b6819b2bb450c802700cd03261b28af2818f0fd43c640a381ce09e203fc007238e01fa042ce0506423522024c391077d00a631b80f1069a087498d8029093252ec00f885f10d601e403d905520fe19cc2f6809f0022028c0248934802304c40348c6f00221f6a024c0f1032206340b740338bda027c0198085053e1e3c3c987df0f8a0324155825e805f03941f2802f063100b62d491e4803303cc0e4400b80921a74005871b0dc61ba4541400b803200b400540b3861a22a204cc1610a8902460998970810f03ec2014055800e01fa012c56d0049012607d850a807b14f406640038d46000a013c07d02e500962ba80d8803f0a9c0ef401780320af401e8017056e15dc59e802d0032031c3684017802e03ec02484130cfa007c2d08cd0803f012420980270282009401e81dd005a007c989809924d5007e00b80fb0092104c33e813d0042007c01e81dd00aa130c075849e80ab00640248413004e41cc07d803d002e19f485782771ecd012609c8019027a03ec010801f002e00f40ee80b3010e015404881a30892044421b84af0766286c31580fd0092034c1ac40b3827200f40ee820f0862050401281dd005a009c989809902ce09cc63c84d30815024609c801901f6008401e81dd00aa068c21b8111092a1a0450f83ad0121015607d802100aa127c09e80fb0042007c01e81dd003202cc98080eba3fa493a059c03d009e0c1a02ac139003203ec010803d081a286c787852f1bed00f607d803d003205a201ec107004e00b400c80050d0209cc8448e9d106e52fc0488039261214d42af807e8073092403f402981ea48aa013c02d0032009c01480fb19821b42014c027003200a2013c02d01f600142d080191d3a09dc0598c7924d600e424490210346009c24181db096a330c3c2860280731684016800500323a7407d80b324d62fb413b908904e604640868039132a00f42d9836701d500f62d0802d24d609cc00c847f0a5200f4273810903da08ca01cc0551d3a4224a0f86af0da61db401c80eb1726470a01cd41f0b6a127c3ee83af03f207c40ff946b007243c426f410d805a49ac3168bed00323a741bc85df021226542da941f0fba144c1d78a8d027504268a58a48820f006416a404b81ba012c0358a7314da299c28d91008097041c578805b162a012c8844107820e019c5738aed01e613ec4854107a21244ec4048b1102da0182081c34d01e2010a080c005093503f607e81011cba0b4c735410185ba0b5c77f40fd9bbe17fc6fb40538382014a000c001034903e6000810081d307041b540e18002041a06fc1c108b5036e0e081d481b307041c140cf8382) (ReplayFast.packedGroup 6 0xcca003c413070e28e2002c00b005e001400d8007164a0004539912d10121eec1a08061042e31740a6844f163a003c568802515ba021401991e3116d00964038889100a1ec44a5894f00c203744c5910d162e2c440cd803a801f00bc00580050036001c5398b25000244b440487bb089e2c740a68c5d10024154030821701ba0b9c0ae8311001e37dc00490350de5003e592912d1012018406e8b9b15ba1fdc007825701e203cc00f89cb1621001e000830d002e000410b80dd2786201440487ef10ce078c0258551219200c425c84e9008e1cfc89c802524820e1c097868d0d2e023419b8493000e024c2d3814900f60b9468e8f448097000406e82170eba03842a2401b8016012c457805900360004017830d28810166043800480970374000802f000a1d7402c805d015a012c03e808717a50176002802f010e008400d806115f601f46a44059805e0c34000403d96060052004c25704c241fc00f4005805e000410b800b01ba0c3400281330012034c59288af08a500260598000800b0004005802f01ba01bc5858b07277215444c9803d160603240048004802b2c1c4a0801480a703c401c40419256249c01440398522007a01ac0dd00d6241c4818028805f00d401c8291005d00e601a80dd00ba010451288e111ba002c5148039140648143db8a1700930a44021c161003d00e601a800b14521db450d802101ba0104512875b00720de41488305009e0c3c3d3801f142a285c31b83390dba23fc3f98a1d1442010c07381db006e50e201ac03500020104512800b145244ec501801b01ae4eea01ac001006a002c06b40358016010451280dd00ba00048b88133143a43f400b8a2906b21e6c00f910f006a287a020d07301ba50ec514875500ba000410d804901f6014c0209427224a280c02c8a2301c6300a02cc0dd287628a43aa805d0a062f948b48a1e80a70004a1d8a2900ba037450e805322ce01c402a8a0312464c3a024d43b0002016451480dd00ba28748b3804880b3037402e8a1b000250ec5148041190e287c5f280551446117489283e50476280a020c001287628a41a0804080a7017410d8a2901ba036450e813308a5012688b8a02805f002c06e9073144a00e400f8637145223fc50e8a2901ba28943ad8039002e010c02482230a22039c017919503b2288c1ac8a2f07ca017a024ca2901ba0174512875b0072238446e8a031aca13ec04c404381ba017451288e111ba13a42fe85231ac900fe3068211018500f627b8352807700fc01d4039843a086402e4035a1fa432ca61880909d202ec41d91530631008e27a8042803f015400f90731589007e02a8035003e0de4509804d0045007e02a800b159200d40398a611426007c0558abe806b01cc06e875b157a00d45308a130042458c03e806501ed00d60058ac9157a01cc1bc8a13060a009a011c055158601cc10a8023157200d40058ac8806b065c370801701ba1d6c27691bf07ca1edc530802f00ce2afa011cac300e608540058ac90db648cc276886310c21fc48288023089e2982011c00b15921db403980dd042a2f0ca3c830503162adc291815d157e23fc30684450e5e008c16482ee803f01cc06e821514c244ec27d92050002217c43287b710663f5455c804901422b0200ac0dd127a01bc0148abe80270a445644005806a13a400980050716054c08040058d5e03a40098055003e00146cc8014806b0004454830526120c1a009c001003e0c1c454805509d21abc52a8035002a004c074403580aa1bac52a80cf002a2a340ed401f80aa000498491f9265a538c18283a91152033c27480db00b23f3c0498a5500790026000821f0a7a132423780090b960cb42de857f27ce021c085907b255a219431a88891602071c58a4009803e1abc01a857f0f1a426c06581f703de00241ec403585d613242378055051a14f400b800123f200e41238391006a042c4548305018e197ca069337074a15ca01ac53d002e00bc1f2803506b2035c8b840358ebe14f418680b3018a1134490401b81ba006c02e84bd00c5006e000807f00360c1446588050f6222a427480170ebe087c0108053022648dc05d81e706223ff40ed8149090a060401a89f91439014e0008305115214f41fb80a700a60bac04a401b8002026c05183f70042026c051808b003605fc06c8a1b02660f3c87140a3943a12f4579409b8002006c010853d00a6022c04a90cb0166035a045c01b0002350c6a4830d01ad01fe29e82ce80cf0ce42224049973e2f540248fe280871b6c8c0908708c61a345ce403d9dae015201dc635105900be07380b48033052426e400180ce286410a80dd00322b940178aed00162bc40008ad70dba1344222402f81ba002c578806700022b5c00c8ae502be445c53340198032449400c80e7005e0e1c00c8523006b005c223402f95da00640d6841301ba002c5788755143224bc499806715c603dc3839163007603bc076814b0ef900660008ad700162bc453387b70079000603f8aeb00ce03740008ae7005e2bb4a1d876b222e2bc453386db0032196c572402f81ba0004573863500ce03cc50c82150eb61c1c571802f14ce13bc0608b9f1216461418b8ae4805f0374033800115ce2864079875b0e0e2b8c00b8635042a103c57884ed11fe2b94291802e8003019c50c821501ba00d457281330086)) (q (ReplayFast.packedGroup 5 0x340048025163a311c06e8083129e1b6c01380f10c6e0d344a5875507762d3c05e80bf004600ac3da888b114e06fc32c91b3210e3df40ca85a90c1219b48f2402b81e218dc1a6905510a201a483f84cd02b217cc0b740238106037408b87b90f461e940a4885110e6008a013c0f10c6e0d343aa833b004e045c3d187a520aa1fd4052806910e60a0c0ad802a804b03c41a6894f010603740128add1736009c08b87a302ae01a2013c33b01e218dc1a6875500f2009c3f687f9115a05ac141802b9efa0c7a013c7bb011e05c4040402581e2037431b808322f6095c0ab8050801303c4002894b129e00bc04180dd032606340c78191163a2b748bd80090fda41543d4888b022a045c8d980bf035e01e43ba87c9266a399a006c0f101ba18dc0d68083002e13a4023812f1622055c006819103622b7408a87a322f64154004400d81e20d3466b800d029d0086148800080370eec06e87b70072481443288891faa217c82a87550c6e027c25280f120fe46cc14185870b5a496c43c87e08033001400080dd00322c1c037893d128248143db8291008603aa00cc0dd0eaa18340008005005e020c00c80dd00c20a4449f801e8033534401c400f88b2007a003c00120e6001c000800b001e037457d806315fe29a449b8939240a1edc0248ad8801f002c06e800f164a1d6c00c400f81ba1d5400c802f001e01f400380210016311c6a44019801e000401780530e0d003e000876d005e001c010800b00b60184035804f001e0d0c1da8097006e35ca007c02f0016016c25e827e800f0004005802f01ba0014041800700c2018c25e829106f251e400f830500da12640ae80b7003200aa003c005005e020c01080010016037402780071a923d1403e8afb15fe24dc49c875b05220de4a3c801f060a2b341a68637009a05740018af924661b6c7b2886702d61824305802c800f0004002800b005e0374148837928f2007c1828637000e003c0728b24801f03c406e863704de1e8c82a828104ae1ea44488339004e24ec56e8b07033a0c9c07387d8800f00bc00280830002088c00580dd15f62bfc19c88ff05122b62002d0730003001488b80050a9a001c0178001042e002c06e801b220e20240128a77001e2c2a012c001005e085c00d802514d6037488388090f760154018814d12f2020458291c715b500c611b8004804b037409981648037002c36f400f82662472003c0050016003c00d806b000e0374000805b007e01ba00dd1170009003e002911700c600bc00080050016016c054806b01ba085c88388090f7603743ae814d089e015c06883d700e9001e32d92cd000e015439a81ed241e) (q (ReplayFast.packedGroup 4 0x23fc291803c801f013c3b686af0d96003c3408388801f1db402786af0d9606748e982230522150424688e8800703740068755001200bc0028083002e001c000800b00c229cc111876d05220de40279479003e0c14568834d0c6e0574001800f01ba007c31b8ad11296253c3aa801707762b745cd824f06720a943f98f45162e02c476a8e9f0c12182c12091e4801f200c0078b06801b002c0008005002e2c9400680dd00b600e4864885f20aa2f8c1b4907e801b002c0998b0b09d203740028b250eb6002453b802f000e0004027947906f22b541828325070e45dc03b801d1ef6308404480d5296100260028007001600bc0d68009001a2b841a48191002604cc0088b0a8027002c004800500b60374592800100322c2c2d88012803300140058009164a016c06e90c910d60034570819112aa256401780830002104c0098029020605d44944011870e037402d8b250eb6005c023812f162a03cc8318b1b0e7e4bb44c6826d011900360058009000a016c06e8b2512aa256400383bb00020a4400f85b10a6600445858c2113162c82004c1ad005e001404180070002002c06e801900120184070920510c24144148801f0c6e43941a1838704fa113c903809d0172015c2848f288013006406e8755035a00bc00280070002002c00d8021003e) (ReplayFast.packedGroup 3 0x100061db418786b10089000e0078003001a002400280070002002c01780390106005c06e863711fe00445318403159d004600884b901ba020c31b88ff04f6005c1dd801314d60be45328a6f070e0a94058824d009e3a7c7668f45048225da009c0dd06f20134201806f15b6024458290c901e2065c2e1401181ba020c31b88ff04f61d5401a801506f20c14008815d12b61372008c0dd008201b2007c0010522007c00180dd001a1d54004802f000a020c005800f00d6240c483809909d20dbc023400f80020a441bc818b001e0374006802f000a020c001801f0c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30147 : (runProg 6 (evenMask 217) (s30147,get4 s30147 0) p30147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z4900,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1907,(R (R Z6144 u40 40) u104 104),Z1907,Z1907⟩,⟨(R u113 Z2744 113),(R Z7119 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z163,Z3811,Z163,Z163⟩,⟨(R Z1153 u24 24),Z5135,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2169 106),Z6428,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4120 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R (R Z5277 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u106 Z2375 106),(R (R Z6647 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3197,(R Z7641 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z586,Z4532,Z586,Z586⟩,⟨Z1735,Z5808,Z1735,Z1735⟩,⟨(R u113 Z2536 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R (R Z7769 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1941,(R Z6196 u82 82),Z1941,Z1941⟩,⟨Z2793,Z7151,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5164,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2193,(R Z6498 u94 94),Z2193,Z2193⟩,⟨(R u63 Z3030 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4186,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1490,(R (R Z5306 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u106 Z2391 106),Z6696,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3228 u94 94),(R Z7689 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4590,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5956,Z1796,Z1796⟩,⟨(R u113 Z2572 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7807,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R Z5012 u76 76),Z935,Z935⟩,⟨(R Z1973 u104 104),(R Z6232 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2841 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z262,Z3978,Z262,Z262⟩,⟨(R u26 Z1291 26),(R (R Z5214 u20 20) u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2264 u42 42),(R Z6552 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3106 124),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4219 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,Z5671,Z1516,Z1516⟩,⟨(R Z2475 u40 40),Z6819,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨Z1822,Z6007,Z1822,Z1822⟩,⟨(R u113 Z2633 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R (R Z5058 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z6316,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R (R Z7238 u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1307 26),(R (R Z5257 u20 20) u84 84),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2343,(R (R Z6604 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z7607 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4356,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1631 u24 24),Z5751,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7742,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4771 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6076 u40 40) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2685,(R (R Z7061 u40 40) u104 104),Z2685,Z2685⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4915 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,Z6156,Z1918,Z1918⟩,⟨Z2755,(R (R Z7123 u94 94) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z167 u20 20),Z3823,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1159 88),Z5144,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2179 106),Z6444,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2956 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1397 26),(R (R Z5282 u20 20) u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 Z2379 106),(R Z6655 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3201,(R (R Z7653 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z591,Z4540,Z591,Z591⟩,⟨(R u106 Z1752 106),Z5815,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2543 49),(R (R Z6975 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R (R Z7778 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1948 u40 40),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u86 Z2798 86),(R (R Z7155 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1242 26),Z5179,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2214,(R (R Z6516 u94 94) u108 108),Z2214,Z2214⟩,⟨(R Z3042 u60 60),(R (R Z7355 u40 40) u104 104),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4202 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1495 u94 94),Z5443,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2398,(R (R Z6724 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u63 Z3237 63),(R Z7693 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4608,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,(R Z5964 u82 82),Z1800,Z1800⟩,⟨(R u49 Z2596 49),Z6999,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R (R Z7822 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R Z5017 u76 76),Z961,Z961⟩,⟨Z1977,Z6256,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z7218 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4008,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1295 26),(R (R Z5221 u20 20) u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2317,Z6568,Z2317,Z2317⟩,⟨(R u124 Z3115 124),Z7574,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z459,(R (R Z4234 u20 20) u84 84),Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5713,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6832 u40 40) u94 94) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4720,Z706,Z706⟩,⟨Z1832,Z6016,Z1832,Z1832⟩,⟨Z2645,Z7025,Z2645,Z2645⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R (R Z5063 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),Z6336,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2906 u104 104),(R (R (R Z7243 u82 82) u94 94) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z295,(R Z4080 u76 76),Z295,Z295⟩,⟨Z1343,(R (R Z5262 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4478,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,Z5758,Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6895,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7748 u40 40) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4776 u20 20) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1885,Z6092,Z1885,Z1885⟩,⟨Z2700,Z7098,Z2700,Z2700⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4920 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z6176 u82 82),Z1923,Z1923⟩,⟨(R Z2776 u22 22),Z7137,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z189 u76 76),Z3831,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5151,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6460,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u26 Z2983 26),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z375 u40 40),Z4154,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5288 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2383,Z6667,Z2383,Z2383⟩,⟨Z3211,(R (R Z7669 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4554,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5859,Z1765,Z1765⟩,⟨(R u49 Z2547 49),(R Z6984 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z7786,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1958,(R Z6212 u82 82),Z1958,Z1958⟩,⟨(R u63 Z2808 63),Z7162,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,Z5187,Z1280,Z1280⟩,⟨(R Z2238 u108 108),Z6534,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7379 u40 40) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4210 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1501 26),Z5613,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3245 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z680,Z4628,Z680,Z680⟩,⟨Z1812,(R Z5988 u94 94),Z1812,Z1812⟩,⟨(R u49 Z2608 49),Z7008,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5025 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2002 u40 40),Z6272,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),(R Z7226 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z277,Z4028,Z277,Z277⟩,⟨(R u26 Z1299 26),(R (R Z5243 u20 20) u84 84),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2328,Z6580,Z2328,Z2328⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7583 u94 94) u108 108),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4240 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5722,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6843 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7725 u94 94) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R Z4740 u76 76),Z715,Z715⟩,⟨Z1847,(R Z6036 u82 82),Z1847,Z1847⟩,⟨(R Z2670 u20 20),Z7032,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5068 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2112 106),(R Z6408 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2926 49),(R Z7248 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4088 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R (R Z5267 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2356,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3165 127),(R Z7626 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4498,Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5778,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4781 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,Z6118,Z1894,Z1894⟩,⟨(R u49 Z2717 49),Z7106,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,(R Z6188 u82 82),Z1931,Z1931⟩,⟨(R u86 Z2783 86),(R (R Z7145 u40 40) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3847,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5159,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2187 106),(R Z6476 u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2997 106),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4174,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5300 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u106 Z2387 106),(R Z6676 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3224,(R Z7678 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),Z4572,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5870,Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R Z6989 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R (R Z7800 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1968,(R Z6222 u82 82),Z1968,Z1968⟩,⟨(R u63 Z2826 63),(R (R Z7177 u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3903,Z244,Z244⟩,⟨(R Z1286 u90 90),(R (R Z5210 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2249,(R (R Z6543 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u127 Z3062 127),(R Z7423 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4215 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1507 26),Z5658,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6772 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7707 u94 94) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4680,Z691,Z691⟩,⟨Z1817,Z5996,Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z7012,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R (R Z7830 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3745,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,(R Z5047 u76 76),Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z6288,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7232 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z285 86),Z4038,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1303 26),(R (R Z5248 u20 20) u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2338,Z6596,Z2338,Z2338⟩,⟨(R u63 Z3125 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4251 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1627 u24 24),Z5740,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2512 49),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4763,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6064,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u124 Z2678 124),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3501⟩⟩,⟨⟨⟨Z146,Z3794,Z146,Z146⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5127,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2128,Z6416,Z2128,Z2128⟩,⟨(R u49 Z2932 49),(R Z7254 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R Z5272 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2363,(R (R Z6640 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3193,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3193,Z3193⟩⟩,⟨⟨Z579,Z4516,Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5802,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6914 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,(R Z7760 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),Z4856,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R Z6128 u94 94),Z1900,Z1900⟩,⟨(R u113 Z2732 113),Z7112,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z6148,Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z7120 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3813,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1154 u24 24),Z5137,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),(R Z6432 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),(R Z7259 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4121 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R (R Z5279 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2376,(R (R Z6648 u40 40) u104 104),Z2376,Z2376⟩,⟨Z3198,(R Z7642 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z587,Z4534,Z587,Z587⟩,⟨(R Z1736 u42 42),Z5810,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2537 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7774,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1942,(R Z6198 u82 82),Z1942,Z1942⟩,⟨(R u86 Z2794 86),(R (R Z7152 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3866,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5167,Z1235,Z1235⟩,⟨Z2198,(R Z6500 u94 94),Z2198,Z2198⟩,⟨(R u63 Z3031 63),(R Z7332 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4188,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1491,(R (R Z5307 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u106 Z2392 106),Z6712,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3229 u94 94),(R (R (R Z7690 u40 40) u94 94) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4600,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,Z5959,Z1797,Z1797⟩,⟨(R u113 Z2573 113),Z6995,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7810 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z5013 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u104 104),Z6244,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2846 127),(R Z7215 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z269,(R (R Z3982 u20 20) u84 84),Z269,Z269⟩,⟨(R u26 Z1292 26),(R (R Z5217 u20 20) u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6556,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3108 124),(R (R Z7471 u40 40) u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4222 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1519 26),Z5704,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2477,(R (R Z6822 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,Z4700,Z697,Z697⟩,⟨Z1826,Z6008,Z1826,Z1826⟩,⟨(R u113 Z2634 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R (R Z5060 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,Z6320,Z2083,Z2083⟩,⟨(R u88 Z2898 88),(R (R Z7239 u82 82) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z291,(R (R (R Z4056 u20 20) u76 76) u84 84),Z291,Z291⟩,⟨(R u26 Z1308 26),(R (R Z5258 u20 20) u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2344,Z6608,Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z7609,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1649 88),Z5755,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2519 49),Z6889,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3292 127),(R Z7743 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4773 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6080,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u124 Z2687 124),(R Z7063 u108 108),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R Z4916 u76 76),Z758,Z758⟩,⟨Z1919,Z6159,Z1919,Z1919⟩,⟨Z2764,(R Z7127 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z174,Z3826,Z174,Z174⟩,⟨(R u88 Z1161 88),Z5145,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2180 106),Z6448,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2958 113),(R Z7266 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z4146,Z349,Z349⟩,⟨Z1400,(R (R Z5284 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u106 Z2380 106),(R Z6656 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3203,(R (R Z7660 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R u106 Z1753 106),Z5834,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2544 49),Z6978,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3335,(R (R Z7779 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4958 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1955,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1955,Z1955⟩,⟨(R u86 Z2799 86),(R (R Z7156 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5183,Z1254,Z1254⟩,⟨Z2229,(R Z6522 u94 94),Z2229,Z2229⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7363 u40 40) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4203 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),Z5464,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z7695 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4610,Z669,Z669⟩,⟨Z1801,Z5968,Z1801,Z1801⟩,⟨(R u49 Z2597 49),Z7001,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z962,(R Z5020 u76 76),Z962,Z962⟩,⟨Z1990,Z6260,Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4012,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u26 Z1296 26),(R (R Z5236 u20 20) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2318,Z6572,Z2318,Z2318⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7577,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4237 u20 20) u84 84),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5716,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6835 u94 94),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7718 u94 94) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,Z4728,Z708,Z708⟩,⟨Z1833,Z6019,Z1833,Z1833⟩,⟨Z2647,Z7026,Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R (R Z5064 u20 20) u84 84),Z1063,Z1063⟩,⟨(R Z2107 u42 42),Z6348,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2912,(R (R Z7244 u82 82) u94 94),Z2912,Z2912⟩⟩,⟨⟨Z300,(R Z4081 u76 76),Z300,Z300⟩,⟨Z1355,(R (R Z5263 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2350,Z6628,Z2350,Z2350⟩,⟨(R u127 Z3162 127),(R Z7618 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5760,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6896 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4778 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,Z6100,Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1924,(R Z6182 u82 82),Z1924,Z1924⟩,⟨(R Z2777 u22 22),(R (R Z7138 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5152,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6466 u40 40) u104 104),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R (R Z7274 u40 40) u82 82) u104 104),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4158,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R (R Z5289 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2384,Z6668,Z2384,Z2384⟩,⟨Z3214,(R (R Z7670 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z622 15),Z4556,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,Z5863,Z1770,Z1770⟩,⟨(R u49 Z2548 49),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R Z7788 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1959,(R (R Z6214 u82 82) u108 108),Z1959,Z1959⟩,⟨(R u63 Z2811 63),(R Z7163 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),Z5189,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2240 u108 108),Z6536,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,(R (R Z4211 u20 20) u84 84),Z429,Z429⟩,⟨Z1503,Z5653,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7704 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,Z4636,Z688,Z688⟩,⟨Z1813,Z5990,Z1813,Z1813⟩,⟨(R u49 Z2609 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R (R Z7827 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z967 u84 84),(R Z5028 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,(R Z6276 u108 108),Z2015,Z2015⟩,⟨(R Z2881 u24 24),(R (R Z7227 u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z281 86),Z4030,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1300 26),(R (R Z5244 u20 20) u84 84),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2329,(R Z6584 u108 108),Z2329,Z2329⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7584 u94 94),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4242 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5724,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z6846,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R Z7726 u94 94) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z718 u94 94),(R Z4747 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1848,Z6040,Z1848,Z1848⟩,⟨(R (R Z2671 u20 20) u60 60),Z7034,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5069 u20 20) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2113 106),Z6410,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2927 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4092 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,(R (R Z5268 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2357,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2357,Z2357⟩,⟨(R u127 Z3166 127),(R Z7633 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z569,Z4500,Z569,Z569⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5779,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6908 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4783 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,Z6120,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R Z7107 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,(R (R Z6190 u82 82) u94 94),Z1932,Z1932⟩,⟨(R u86 Z2788 86),Z7146,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5160,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6494 u94 94),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u124 Z3002 124),(R Z7282 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4176,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1467,(R (R Z5302 u20 20) u84 84),Z1467,Z1467⟩,⟨Z2388,(R Z6679 u108 108),Z2388,Z2388⟩,⟨(R Z3225 u94 94),(R Z7680 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4576,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5874,Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R Z6991 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,(R (R Z7801 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5008 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1969,(R Z6223 u82 82),Z1969,Z1969⟩,⟨(R u127 Z2834 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,(R (R Z3907 u20 20) u84 84),Z247,Z247⟩,⟨Z1287,(R (R Z5211 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2251,(R (R Z6544 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u127 Z3063 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4216 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z5659,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6786 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7708 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z692,Z4684,Z692,Z692⟩,⟨Z1818,(R (R Z6002 u40 40) u104 104),Z1818,Z1818⟩,⟨(R u113 Z2623 113),Z7014,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R (R Z7831 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),(R Z5050 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),Z6292,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7233 u82 82) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4052 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1304 26),(R (R Z5249 u20 20) u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2339,Z6598,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z7592 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4328,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1628 u24 24),Z5742,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7736 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4764,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6068,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2679,(R Z7047 u82 82),Z2679,Z2679⟩,Z3505⟩⟩,⟨⟨⟨Z152,Z3795,Z152,Z152⟩,⟨Z1129,Z5128,Z1129,Z1129⟩,⟨Z2135,Z6420,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z7255 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4106 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R (R Z5273 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2364,(R (R Z6642 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3194,(R Z7637 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z580,Z4518,Z580,Z580⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨(R u113 Z2533 113),(R Z6915 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7761 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4859,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,Z6136,Z1901,Z1901⟩,⟨(R u113 Z2738 113),(R Z7113 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4910 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,(R Z6151 u108 108),Z1913,Z1913⟩,⟨Z2750,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z165 u20 20),Z3816,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1156 88),Z5138,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2171 106),Z6436,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2953 113),(R (R Z7260 u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4122 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R (R Z5280 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2377,(R (R Z6651 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3199,(R (R Z7645 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z588,Z4536,Z588,Z588⟩,⟨(R Z1737 u42 42),Z5811,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2540 113),Z6970,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z7775,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1943,(R Z6200 u82 82),Z1943,Z1943⟩,⟨(R u86 Z2795 86),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1236 26),Z5168,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2199,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2199,Z2199⟩,⟨(R u63 Z3035 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4194 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1492,(R (R Z5309 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u106 Z2393 106),(R Z6720 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3232 63),(R Z7691 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4604,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,(R Z5962 u82 82),Z1798,Z1798⟩,⟨(R u113 Z2575 113),(R Z6996 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R Z7811 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z5015 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,Z6248,Z1975,Z1975⟩,⟨(R u127 Z2847 127),(R (R Z7216 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4002,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1293 26),(R (R Z5218 u20 20) u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,Z6558,Z2295,Z2295⟩,⟨(R u124 Z3110 124),(R Z7567 u94 94),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4230 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1524 u22 22),Z5708,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2478 u40 40),(R Z6824 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4710,Z702,Z702⟩,⟨Z1827,(R Z6011 u108 108),Z1827,Z1827⟩,⟨(R u113 Z2635 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R (R Z5061 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2095,(R (R Z6323 u40 40) u104 104),Z2095,Z2095⟩,⟨(R u88 Z2900 88),(R (R Z7240 u82 82) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4064 u76 76),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u26 Z1314 26),(R (R Z5259 u20 20) u84 84),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2345,(R Z6612 u108 108),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),Z5756,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2520 49),Z6892,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3293 127),Z7744,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4774 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z6084 u108 108),Z1871,Z1871⟩,⟨(R u124 Z2690 124),(R (R Z7075 u40 40) u104 104),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4917 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,Z6168,Z1920,Z1920⟩,⟨Z2767,(R (R Z7130 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R u88 Z1162 88),Z5147,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2181 106),(R Z6452 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2965,(R Z7269 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,⟨(R u26 Z1406 26),(R (R Z5286 u20 20) u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u106 Z2381 106),Z6660,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3208,(R (R Z7667 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z619 15),Z4550,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1756 106),Z5853,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2545 49),(R Z6982 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3341,(R (R Z7780 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z4991 u76 76),Z811,Z811⟩,⟨Z1956,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1956,Z1956⟩,⟨Z2800,(R (R Z7157 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,Z5184,Z1273,Z1273⟩,⟨(R Z2236 u108 108),(R Z6530 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7370 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4206 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u94 94),Z5589,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6741 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3240 63),(R Z7696 u94 94),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z671,Z4618,Z671,Z671⟩,⟨Z1808,Z5980,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3403,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z5023 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1998 u40 40),(R (R Z6266 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,(R Z7221 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z275,Z4014,Z275,Z275⟩,⟨(R u26 Z1297 26),(R (R Z5237 u20 20) u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2319,(R (R Z6575 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u124 Z3119 124),(R Z7578 u94 94),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4238 u20 20) u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5720,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2503 u108 108),Z6839,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7722 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,(R Z4733 u76 76),Z710,Z710⟩,⟨Z1834,Z6028,Z1834,Z1834⟩,⟨(R Z2668 u60 60),(R Z7027 u108 108),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R (R Z5065 u20 20) u84 84),Z1064,Z1064⟩,⟨(R Z2108 u42 42),Z6402,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2914 49),(R (R Z7246 u82 82) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4084 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,(R (R Z5264 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2351,(R (R Z6631 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z7622,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6898,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7750 u40 40) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4779 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z6102 u82 82),Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z7101,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,(R Z6184 u82 82),Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R Z7140 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3842,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5153,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6468 u40 40) u104 104),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u124 Z2992 124),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4168,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1452,(R (R Z5291 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u106 Z2385 106),Z6669,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3217,(R (R Z7671 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z630 15),Z4560,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,Z5865,Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z6986 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1960,(R (R Z6216 u82 82) u108 108),Z1960,Z1960⟩,⟨(R u63 Z2814 63),(R Z7166 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),Z5191,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4212 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z5654,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1814,Z5991,Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z7010,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R (R Z7828 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨Z969,(R Z5042 u76 76),Z969,Z969⟩,⟨Z2019,Z6280,Z2019,Z2019⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7229 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z282,Z4034,Z282,Z282⟩,⟨(R u26 Z1301 26),(R (R Z5246 u20 20) u84 84),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2330,Z6588,Z2330,Z2330⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z7586 u94 94),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4249 u20 20) u84 84),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5729,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7728 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,(R (R Z4751 u20 20) u84 84),Z719,Z719⟩,⟨Z1854,Z6052,Z1854,Z1854⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R Z7042 u82 82) u94 94),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,Z3498⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨(R u86 Z1112 86),(R (R Z5070 u20 20) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2115 106),Z6412,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2929 49),(R Z7251 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4098 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,(R (R Z5269 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2358,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2358,Z2358⟩,⟨Z3175,(R Z7634 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z574,Z4502,Z574,Z574⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5782,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4838,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,⟨(R u113 Z2727 113),Z7109,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,(R (R Z6192 u82 82) u94 94),Z1933,Z1933⟩,⟨(R u86 Z2789 86),(R Z7147 u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5161,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2191,(R Z6496 u94 94),Z2191,Z2191⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z7290 u82 82),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4178,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1470,(R (R Z5303 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2389,(R Z6684 u108 108),Z2389,Z2389⟩,⟨(R Z3226 u94 94),(R Z7681 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5930,Z1789,Z1789⟩,⟨(R u113 Z2569 113),Z6992,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R (R Z7802 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5009 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1971 u104 104),(R Z6227 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z7191 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z249,Z3958,Z249,Z249⟩,⟨(R u26 Z1289 26),(R (R Z5212 u20 20) u84 84),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2260,Z6548,Z2260,Z2260⟩,⟨(R u124 Z3099 124),(R (R Z7446 u40 40) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4217 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1512 26),Z5660,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2454,(R (R Z6811 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7711 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z4692,Z693,Z693⟩,⟨Z1820,(R (R Z6003 u40 40) u104 104),Z1820,Z1820⟩,⟨(R u113 Z2624 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R Z7832 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R Z5053 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),Z6300,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,(R Z7234 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z288,(R (R (R Z4053 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨(R u26 Z1305 26),(R (R Z5254 u20 20) u84 84),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2340,Z6600,Z2340,Z2340⟩,⟨(R u63 Z3128 63),Z7596,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4332,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,Z5747,Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7739,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4767,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1867 u104 104),Z6072,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u124 Z2681 124),(R (R Z7048 u82 82) u108 108),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3506⟩⟩,⟨⟨⟨Z159,Z3799,Z159,Z159⟩,⟨Z1141,Z5129,Z1141,Z1141⟩,⟨(R u106 Z2167 106),(R (R Z6422 u40 40) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2943 113),(R Z7256 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4108 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R (R Z5274 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2368,(R (R Z6643 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3195,(R (R Z7638 u94 94) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z581,Z4520,Z581,Z581⟩,⟨(R Z1733 u42 42),Z5806,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2534 113),(R Z6916 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7764,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),Z4894,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,(R (R Z6142 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u113 Z2739 113),Z7114,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R Z4911 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,(R Z6152 u108 108),Z1917,Z1917⟩,⟨Z2753,(R Z7122 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R Z166 u20 20),Z3817,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1158 88),Z5139,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2172 106),Z6438,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2955 113),(R Z7264 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4123 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1395 26),(R (R Z5281 u20 20) u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2378,(R (R Z6652 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3200,(R Z7647 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z590,Z4538,Z590,Z590⟩,⟨(R u106 Z1749 106),Z5813,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2542 49),(R Z6971 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1944,(R Z6204 u82 82),Z1944,Z1944⟩,⟨(R u86 Z2797 86),(R (R Z7154 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1239 26),Z5178,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2204,(R Z6512 u94 94),Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R (R Z4201 u20 20) u84 84),Z406,Z406⟩,⟨(R Z1494 u94 94),(R (R Z5311 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2394,Z6721,Z2394,Z2394⟩,⟨(R u63 Z3234 63),(R (R Z7692 u94 94) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4606,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,(R Z5963 u82 82),Z1799,Z1799⟩,⟨Z2594,Z6997,Z2594,Z2594⟩,⟨Z3395,Z7813,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R Z5016 u76 76),Z960,Z960⟩,⟨(R Z1976 u104 104),(R Z6252 u94 94),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7217 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4006,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u26 Z1294 26),(R (R Z5219 u20 20) u84 84),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨(R u124 Z3112 124),(R (R Z7571 u40 40) u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z455,(R (R Z4232 u20 20) u84 84),Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5711,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),Z6825,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3257 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z4712,Z704,Z704⟩,⟨Z1828,(R Z6012 u108 108),Z1828,Z1828⟩,⟨(R u113 Z2636 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R (R Z5062 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),Z6328,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2903 88),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4076 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1341,(R (R Z5260 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2347,Z6616,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4472,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),Z5757,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2522 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),Z7746,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4775 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,Z6088,Z1873,Z1873⟩,⟨(R Z2696 u84 84),(R Z7096 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),(R Z4918 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,(R Z6172 u82 82),Z1922,Z1922⟩,⟨(R Z2775 u22 22),(R Z7132 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1181,Z5148,Z1181,Z1181⟩,⟨(R u106 Z2182 106),Z6458,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u26 Z2972 26),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z354,Z4152,Z354,Z354⟩,⟨(R u124 Z1427 124),(R (R Z5287 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2382,Z6663,Z2382,Z2382⟩,⟨Z3209,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z620 15),Z4552,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1761,Z5856,Z1761,Z1761⟩,⟨(R u49 Z2546 49),(R Z6983 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R (R Z7781 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4997 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1957,(R Z6210 u82 82),Z1957,Z1957⟩,⟨Z2806,(R Z7158 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨(R Z2237 u108 108),(R Z6532 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4209 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1499,Z5611,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7697 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z679,Z4620,Z679,Z679⟩,⟨Z1809,(R Z5986 u94 94),Z1809,Z1809⟩,⟨(R u49 Z2606 49),Z7007,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3420,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z965 u84 84),(R Z5024 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2001 u40 40),(R (R Z6268 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z7222 u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z276 86),Z4018,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1298 26),(R (R Z5238 u20 20) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2326,(R (R Z6576 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4239 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5721,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6841 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,(R (R (R Z4734 u20 20) u76 76) u84 84),Z712,Z712⟩,⟨Z1838,Z6032,Z1838,Z1838⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z7029 u108 108),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R (R Z5067 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u106 Z2110 106),(R Z6406 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2920 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4086 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R (R Z5265 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2352,(R (R Z6632 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z7623 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4494,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5775,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6904 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4780 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R Z6104 u82 82),Z1893,Z1893⟩,⟨(R u49 Z2712 49),(R Z7102 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,(R Z6186 u82 82),Z1930,Z1930⟩,⟨(R Z2779 u22 22),Z7144,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3845,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),Z5156,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6474 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4170,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5299 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u106 Z2386 106),Z6672,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3220,(R (R Z7672 u40 40) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),Z4568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5867,Z1786,Z1786⟩,⟨(R u49 Z2550 49),(R (R Z6987 u94 94) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z7799 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5003 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1967,(R Z6220 u82 82),Z1967,Z1967⟩,⟨(R u63 Z2815 63),(R Z7176 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R (R Z5209 u20 20) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2247,(R (R Z6542 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3061 127),(R Z7412 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4213 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1506 26),Z5655,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6759 u82 82) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7706 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z4678,Z690,Z690⟩,⟨Z1815,Z5992,Z1815,Z1815⟩,⟨(R u113 Z2621 113),(R Z7011 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R (R Z7829 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3742,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R Z5046 u76 76),Z1023,Z1023⟩,⟨Z2022,Z6283,Z2022,Z2022⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z283 86),Z4036,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1302 26),(R (R Z5247 u20 20) u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2331,Z6590,Z2331,Z2331⟩,⟨Z3124,(R Z7587 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z512,(R (R Z4250 u20 20) u84 84),Z512,Z512⟩,⟨Z1606,Z5739,Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7733,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4759,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1860,(R Z6060 u94 94),Z1860,Z1860⟩,⟨(R (R Z2673 u20 20) u60 60),(R Z7044 u82 82),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5072 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2116 106),Z6414,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2930 49),(R (R Z7252 u82 82) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4100 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,(R (R Z5271 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2362,(R (R Z6639 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3177,(R Z7635 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z576,Z4510,Z576,Z576⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6911 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7758,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R Z6126 u94 94),Z1899,Z1899⟩,⟨(R u113 Z2731 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,(R Z6194 u82 82),Z1934,Z1934⟩,⟨(R u86 Z2792 86),Z7149,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3855,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),Z5162,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2192,(R Z6497 u94 94),Z2192,Z2192⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z7321 u94 94),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4180,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1471,(R (R Z5304 u20 20) u84 84),Z1471,Z1471⟩,⟨Z2390,(R Z6688 u108 108),Z2390,Z2390⟩,⟨(R Z3227 u94 94),(R Z7688 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4588,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R Z5934 u108 108),Z1791,Z1791⟩,⟨(R u113 Z2570 113),Z6993,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,Z7806,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5011 u76 76),Z917,Z917⟩,⟨(R Z1972 u104 104),(R Z6228 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2840 127),(R Z7194 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z258,(R Z3976 u76 76),Z258,Z258⟩,⟨(R u26 Z1290 26),(R (R Z5213 u20 20) u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6551 u108 108),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3101 124),(R (R Z7461 u40 40) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4218 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1513 26),Z5662,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2466,(R Z6818 u94 94),Z2466,Z2466⟩,⟨(R u127 Z3253 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4694,Z694,Z694⟩,⟨Z1821,(R (R Z6004 u40 40) u104 104),Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7836 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),(R Z5055 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),Z6312,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2889 88),(R Z7237 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u86 Z289 86),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u26 Z1306 26),(R (R Z5255 u20 20) u84 84),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2342,(R (R Z6603 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3137 63),Z7604,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4348,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),Z5749,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2516 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3274 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4769 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1868 u108 108),(R (R Z6075 u40 40) u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2684 124),(R Z7049 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3517⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3810,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1142,Z5134,Z1142,Z1142⟩,⟨(R u106 Z2168 106),(R (R Z6423 u40 40) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2946 113),(R Z7257 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4112 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R (R Z5276 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2370 u42 42),(R (R Z6644 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3196,(R Z7639 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z585,Z4524,Z585,Z585⟩,⟨(R Z1734 u42 42),Z5807,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2535 113),(R Z6921 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,Z7766,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R (R Z6143 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u113 Z2743 113),(R Z7118 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30147 ok30147)
