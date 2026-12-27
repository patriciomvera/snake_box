import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s15603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098959680723877908) (lf 57349) (lf 57349)) (lf 4093992997) (lf 53332555702301) (lf 92367030124568)) (node (node (lf 11476885643) (lf 1098979471933243428) (lf 11476885643) (lf 11476885643)) (lf 1515577) (lf 8389501005) (lf 524340)) (node (node (lf 1220629) (lf 909828284765110320) (lf 1220629) (lf 1220629)) (lf 565315) (lf 3162407) (lf 846751500763168776)) (node (node (lf 319523) (lf 8707800054874742849596) (lf 319523) (lf 319523)) (lf 1513254010252525584) (lf 3252619) (lf 1098955282677268492))) (node (node (node (lf 1409359877) (lf 8707908119275567382548) (lf 1409359877) (lf 1409359877)) (lf 11068532865974057385996) (lf 1876131) (lf 14227767320)) (node (node (lf 85771571798154) (lf 1062960569982205988) (lf 85771571798154) (lf 85771571798154)) (lf 66524279119897) (lf 66528305913909) (lf 100063611977782)) (node (node (lf 12282159239) (lf 1044942872669356080) (lf 12282159239) (lf 12282159239)) (lf 1026937276495052932) (lf 3506491) (lf 7231889363602151653384)) (node (lf 127005338443943) (lf 46734814781461) (lf 11678277678) (lf 990868890009862156))) (node (node (node (lf 4764803079) (lf 909820588183601188) (lf 4764803079) (lf 4764803079)) (lf 11215908654132681310224) (lf 7852564517) (lf 10469998620)) (node (node (lf 1187857) (lf 8707908129171172032550) (lf 1187857) (lf 1187857)) (lf 103366643826858) (lf 68727329366109) (lf 13825409102)) (node (node (lf 1286173) (lf 1062977062656868400) (lf 1286173) (lf 1286173)) (lf 1053955576127045770) (lf 3293511) (lf 7674674271766769500168)) (node (lf 31339370061861) (lf 134704470319253) (lf 79172890460176) (lf 8707709956493916209164))) (node (node (node (lf 9740061028098951421956) (lf 828760191729549348) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 64325255864357) (lf 1621361843598311524) (lf 92367298756648)) (node (node (lf 936836693155233928) (lf 7453331375972059414570) (lf 936836693155233928) (lf 936836693155233928)) (lf 12685099164) (lf 3293449) (lf 7453115184498247565320)) (node (node (lf 1319067) (lf 7674692312553558081592) (lf 1319067) (lf 1319067)) (lf 59929625468997) (lf 3473761) (lf 8559955859918876213260)) (node (lf 127554691580040) (lf 5839167513) (lf 963849490866372624) (lf 882786895388770324)))) (node (node (node (node (lf 1106053) (lf 7674647256766074994708) (lf 1106053) (lf 1106053)) (lf 7315365931) (lf 14832844956) (lf 426008)) (node (node (lf 15944059559947) (lf 936852081955274788) (lf 15944059559947) (lf 15944059559947)) (lf 66524279136309) (lf 1941713) (lf 14227767348)) (node (node (lf 83418980840614172431630340) (lf 1098979471933243440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1614019) (lf 3326251) (lf 990866690986508296)) (node (node (lf 1400995) (lf 8707854098070271393852) (lf 1400995) (lf 1400995)) (lf 1728595) (lf 3375485) (lf 6789167508031340363788))) (node (node (node (lf 2483134469) (lf 91262686642212) (lf 2483134469) (lf 2483134469)) (lf 96218744414351) (lf 1990891) (lf 1015832)) (node (node (lf 3154255887) (lf 1098992666072973348) (lf 3154255887) (lf 3154255887)) (lf 66524279021593) (lf 16443654372) (lf 13825065024)) (node (node (lf 31337759285257) (lf 1062958370958917680) (lf 31337759285257) (lf 31337759285257)) (lf 56630687883271) (lf 3440961) (lf 9002776794681489833992)) (node (lf 8486285992611741450374) (lf 7852433477) (lf 102265521143866) (lf 6936777489418304241676))) (node (node (node (lf 11208302727) (lf 97859890708516) (lf 11208302727) (lf 11208302727)) (lf 133603213631667) (lf 15638241477) (lf 92363272126504)) (node (node (lf 44533509398537) (lf 882798990016774186) (lf 44533509398537) (lf 44533509398537)) (lf 1548349) (lf 14020088509751603462204) (lf 14362280022)) (node (node (lf 86322065875085) (lf 9002893911361545863218) (lf 86322065875085) (lf 86322065875085)) (lf 59928820162635) (lf 3293515) (lf 7674692286165279014920)) (node (lf 57728185999397) (lf 134704470204565) (lf 756683907336044560) (lf 8117450174931155845132))) (node (node (node (lf 79174032212100) (lf 909824986230177828) (lf 79174032212100) (lf 79174032212100)) (lf 64325524299797) (lf 15638257833) (lf 11275305000)) (node (node (lf 5570207763) (lf 9002857878166480322602) (lf 5570207763) (lf 5570207763)) (lf 12685099164) (lf 3178773) (lf 9002641686692668473352)) (node (node (lf 1237135) (lf 8560226100085774745656) (lf 1237135) (lf 1237135)) (lf 1695823) (lf 3260771) (lf 765688905285795852)) (node (lf 90068884532267569981440010) (lf 8120967253) (lf 113259361976336) (lf 1044916484390027284)))) (node (node (node (node (lf 1138823) (lf 7231970434992514236436) (lf 1138823) (lf 1138823)) (lf 7315267621) (lf 843877) (lf 100062001020952)) (node (node (lf 42333143965709) (lf 1062952873400696868) (lf 42333143965709) (lf 42333143965709)) (lf 31339772715033) (lf 7852679219) (lf 12214337590)) (node (node (lf 85771907383428) (lf 936852081955274800) (lf 85771907383428) (lf 85771907383428)) (lf 1613893) (lf 3359023) (lf 6272640657369000624136)) (node (node (lf 1368103) (lf 8707773037675025088580) (lf 1368103) (lf 1368103)) (lf 102158438020455122562727954) (lf 100066497314840) (lf 9002776796880513089548))) (node (node (node (lf 4630814725) (lf 1044926379994693668) (lf 4630814725) (lf 4630814725)) (lf 11745411214) (lf 7315726437) (lf 8053850136)) (node (node (lf 11745239183) (lf 1099008059235991588) (lf 11745239183) (lf 11745239183)) (lf 12416630952) (lf 16443539668) (lf 8053686336)) (node (node (lf 3959660571) (lf 945870276460675120) (lf 3959660571) (lf 3959660571)) (lf 12027736550504384708614) (lf 3195205) (lf 936823494652854280)) (node (lf 26940786663461) (lf 51132995510293) (lf 14362894422) (lf 8560117989505461846028))) (node (node (node (lf 11208417415) (lf 108856349163556) (lf 11208417415) (lf 11208417415)) (lf 1089973376418857106) (lf 1892455) (lf 837761893963087912)) (node (node (lf 79724190736521) (lf 1044928579018031146) (lf 79724190736521) (lf 79724190736521)) (lf 4362575925) (lf 3219847) (lf 117654187327564)) (node (node (lf 103914654638221) (lf 9002920932959310135346) (lf 103914654638221) (lf 103914654638221)) (lf 42336231399437) (lf 3162451) (lf 8560199052099731406856)) (node (lf 57727649128457) (lf 1098999269653250196) (lf 756683910557270032) (lf 8707800028486463782924))) (node (node (node (lf 2885787659) (lf 1044932977064558628) (lf 2885787659) (lf 2885787659)) (lf 101717107957927) (lf 7315742795) (lf 11677564974)) (node (node (lf 12013707411) (lf 882803388063301680) (lf 12013707411) (lf 12013707411)) (lf 516151) (lf 3326229) (lf 6567707497755597504520)) (node (node (lf 4362346525) (lf 8707746011679214305340) (lf 4362346525) (lf 4362346525)) (lf 114363102478478) (lf 3211625) (lf 846753699786424332)) (node (lf 837765199679471754) (lf 1794139) (lf 9664462864) (lf 8707628896098669903892)))) (node (node (node (node (lf 1597579) (lf 7748515297854340235284) (lf 1597579) (lf 1597579)) (lf 4093943821) (lf 106994141370981130044981282) (lf 6442975256)) (node (node (lf 86321394720901) (lf 1062957271447273508) (lf 86321394720901) (lf 86321394720901)) (lf 35737953542169) (lf 16309182643) (lf 12214435894)) (node (node (lf 116558702747780) (lf 1098981670956531760) (lf 116558702747780) (lf 116558702747780)) (lf 125908377182341) (lf 3326259) (lf 765686706665242632)) (node (node (lf 88859811084653856798556166) (lf 8707908145663846449220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5704933445) (lf 10939727896) (lf 882782497342357516))) (node (node (node (lf 10000375941) (lf 828755793682972708) (lf 10000375941) (lf 10000375941)) (lf 35737416622097) (lf 7852630117) (lf 102265050841116)) (node (node (lf 11745222791) (lf 936839987327270950) (lf 11745222791) (lf 11745222791)) (lf 103916399648939) (lf 8121131065) (lf 786508)) (node (node (lf 14698127515) (lf 1098992666072973360) (lf 14698127515) (lf 14698127515)) (lf 58829174317131) (lf 3342661) (lf 7453286321284087955464)) (node (lf 26940786663433) (lf 134705007206611) (lf 756683904919994384) (lf 7305757406889440149516))) (node (node (node (lf 9739988966106397196292) (lf 120952453464100) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 64324987412517) (lf 15638257863) (lf 927833887450071080)) (node (node (lf 114909770817677) (lf 8117369126630537445418) (lf 114909770817677) (lf 114909770817677)) (lf 68723839311901) (lf 3326211) (lf 630578717038575624)) (node (node (lf 6936696433977169445004) (lf 8560280139982768406578) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 44535388872717) (lf 3293523) (lf 9003074032256896827400)) (node (lf 128104447402121) (lf 118211594469526) (lf 100065222246416) (lf 81367081975828))) (node (node (node (lf 10403029131) (lf 882806686598234148) (lf 10403029131) (lf 10403029131)) (lf 101167352135846) (lf 15906726059) (lf 11677958190)) (node (node (lf 12013756563) (lf 1098976173398310960) (lf 12013756563) (lf 12013756563)) (lf 11806208975238779568176) (lf 3195173) (lf 765686706262540296)) (node (node (lf 6509830161) (lf 8707755018878469062716) (lf 6509830161) (lf 6509830161)) (lf 53331750412365) (lf 3482023) (lf 936825693676011532)) (node (lf 3288686629) (lf 120960977617050) (lf 819747494782369816) (lf 882786895388868628))))) (node (node (node (node (node (lf 548869) (lf 7231925398996240449556) (lf 548869) (lf 548869)) (lf 2885984269) (lf 68725987057693) (lf 11677319192)) (node (node (lf 13624500363) (lf 882808885621522468) (lf 13624500363) (lf 13624500363)) (lf 35737953558581) (lf 15906717924) (lf 8053588020)) (node (node (lf 46732801155093) (lf 936849882931986480) (lf 46732801155093) (lf 46732801155093)) (lf 581699) (lf 3211559) (lf 891787497707962376)) (node (node (lf 352291) (lf 8560235109484052758588) (lf 352291) (lf 352291)) (lf 1513262256791060496) (lf 3449251) (lf 6936723446222775697420))) (node (node (node (lf 2483101701) (lf 9003056024455457079316) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 1925351) (lf 14362001432)) (node (node (lf 85771370446980) (lf 1098989367538040868) (lf 85771370446980) (lf 85771370446980)) (lf 35737953443865) (lf 112434528969722038816768052) (lf 12482773050)) (node (node (lf 14429642887) (lf 1062957271447273520) (lf 14429642887) (lf 14429642887)) (lf 1026937276495052932) (lf 3350935) (lf 7305676339897124077576)) (node (lf 100616656707719) (lf 64327135158293) (lf 100066497396790) (lf 1044912086343614476))) (node (node (node (lf 4765048839) (lf 936842186350477348) (lf 4765048839) (lf 4765048839)) (lf 92487031301390908245950482) (lf 6778560549) (lf 95668786282536)) (node (node (lf 26939175837705) (lf 9003074048749571244070) (lf 26939175837705) (lf 26939175837705)) (lf 103366643826842) (lf 68727329366077) (lf 14227865684)) (node (node (lf 33537050976269) (lf 1099005860212703280) (lf 33537050976269) (lf 33537050976269)) (lf 1053962173196812426) (lf 3342663) (lf 8560117987306438590472)) (node (lf 26940786647049) (lf 134705007206597) (lf 85771570872336) (lf 9002857861673805905932))) (node (node (node (lf 92918464454791) (lf 846774590507466788) (lf 92918464454791) (lf 92918464454791)) (lf 64325255864341) (lf 1621353597059760168) (lf 11274911784)) (node (node (lf 936836693155217544) (lf 7674692304856976687146) (lf 936836693155217544) (lf 936836693155217544)) (lf 1548474) (lf 3326217) (lf 8117197971152999383048)) (node (node (lf 1319063) (lf 8560136028093227171896) (lf 1319063) (lf 1319063)) (lf 51132458639373) (lf 3490145) (lf 8707529812508821061644)) (node (lf 127555698237576) (lf 8120967255) (lf 79171280175120) (lf 891794094777729044)))) (node (node (node (node (lf 1138821) (lf 8560090972305744085012) (lf 1138821) (lf 1138821)) (lf 7315218445) (lf 121510666338460) (lf 8053489688)) (node (node (lf 1946263563) (lf 945859281344233508) (lf 1946263563) (lf 1946263563)) (lf 35737953558569) (lf 1908945) (lf 786484)) (node (node (lf 83418980840616371454885892) (lf 882808885621522480) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1630403) (lf 3391789) (lf 1044909887320260616)) (node (node (lf 1466531) (lf 8707908141265799938108) (lf 1466531) (lf 1466531)) (lf 102158438020456222141603906) (lf 3391869) (lf 6936741460621285212172))) (node (node (node (lf 4630618117) (lf 828753594659684388) (lf 4630618117) (lf 4630618117)) (lf 96218677297294) (lf 1925283) (lf 117653516156952)) (node (node (lf 5301739535) (lf 1062970465587003428) (lf 5301739535) (lf 5301739535)) (lf 12416630952) (lf 16443654356) (lf 786496)) (node (node (lf 1677893641) (lf 936859778536783920) (lf 1677893641) (lf 1677893641)) (lf 12027736550504854511682) (lf 3473729) (lf 801715503818473480)) (node (lf 8486322021408760414342) (lf 5704818709) (lf 10939727936) (lf 9002812825677532119052))) (node (node (node (lf 13355786375) (lf 101158828245028) (lf 13355786375) (lf 13355786375)) (lf 837769598262853778) (lf 16443613413) (lf 11274715176)) (node (node (lf 82208726765350394861289480) (lf 891806189405732906) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4362575931) (lf 3162371) (lf 983136)) (node (node (lf 103914386186381) (lf 8117459203021131530290) (lf 103914386186381) (lf 103914386186381)) (lf 44535388921869) (lf 3211601) (lf 8560136001704948105224)) (node (lf 57727112224777) (lf 990909030104334484) (lf 7895963147455695224848) (lf 8707745985290935238668))) (node (node (node (lf 92368171745412) (lf 936846584397053988) (lf 92368171745412) (lf 92368171745412)) (lf 64324987297813) (lf 15638241449) (lf 92367030419496)) (node (node (lf 5570453523) (lf 8707800044979138199594) (lf 5570453523) (lf 5570453523)) (lf 1548444) (lf 3195157) (lf 666607514057605128)) (node (node (lf 87971266216078) (lf 9003074058645175894072) (lf 87971266216078) (lf 87971266216078)) (lf 44535523139655) (lf 3309923) (lf 76969035464716)) (node (lf 102816082649227) (lf 6510256153) (lf 116557896908816) (lf 1062930883167944724)))) (node (node (node (node (lf 1204359) (lf 7674692292762348781588) (lf 1204359) (lf 1204359)) (lf 4094042125) (lf 876647) (lf 100063611633688)) (node (node (lf 5167521805) (lf 1098981670956531748) (lf 5167521805) (lf 5167521805)) (lf 66524279136297) (lf 7718199347) (lf 100060658925622)) (node (node (lf 116558702747794) (lf 990895278289027120) (lf 116558702747794) (lf 116558702747794)) (lf 11953868503918561476612) (lf 3326257) (lf 747672308155727880)) (node (node (lf 56627600613383) (lf 8117504248913009967172) (lf 56627600613383) (lf 56627600613383)) (lf 120410953392339) (lf 10939269144) (lf 801717702841729036))) (node (node (node (lf 9463472261) (lf 1062940778772611108) (lf 9463472261) (lf 9463472261)) (lf 3288719401) (lf 7852597349) (lf 756690503600504860)) (node (node (lf 13892722831) (lf 6936741474914936373286) (lf 13892722831) (lf 13892722831)) (lf 1515688) (lf 8121147447) (lf 8053850176)) (node (node (lf 10537361555) (lf 990906273405468720) (lf 10537361555) (lf 10537361555)) (lf 963883583311200390) (lf 3227973) (lf 1044909887320358920)) (node (lf 22542605918217) (lf 64327672045589) (lf 1335392) (lf 8707691942095406694412))) (node (node (node (lf 13355901063) (lf 111055640854564) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 7047274567) (lf 102265856147496)) (node (node (lf 114908697059469) (lf 1062942977795948586) (lf 114908697059469) (lf 114908697059469)) (lf 68723839311925) (lf 3260675) (lf 117655797940300)) (node (node (lf 103914386137229) (lf 8117504239017405317170) (lf 103914386137229) (lf 103914386137229)) (lf 59928551710733) (lf 3195219) (lf 8707773004689676255240)) (node (lf 57728185999369) (lf 1761367) (lf 95667175669776) (lf 8707854071681992327180))) (node (node (node (lf 5033271307) (lf 1062947375842476068) (lf 5033271307) (lf 5033271307)) (lf 101717107957911) (lf 7315742763) (lf 113261375242286)) (node (node (lf 14161191059) (lf 936846584397054000) (lf 14161191059) (lf 14161191059)) (lf 516143) (lf 3391773) (lf 6936642379230459625480)) (node (node (lf 6509830173) (lf 9002893916859104002108) (lf 6509830173) (lf 6509830173)) (lf 114363102445710) (lf 3309929) (lf 882782497342259212)) (node (lf 1053944579064422562) (lf 51133398278219) (lf 9664659472) (lf 801722100888240148)))) (node (node (node (node (lf 7158066364012550996100) (lf 9002893894868871446548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7315365925) (lf 1892581) (lf 8053587992)) (node (node (lf 702640716170477700) (lf 1098986069003108388) (lf 702640716170477700) (lf 702640716170477700)) (lf 66524816023605) (lf 2007157) (lf 12214599734)) (node (node (lf 3691192343) (lf 909834881834975280) (lf 3691192343) (lf 3691192343)) (lf 125358554259650) (lf 3359031) (lf 6567806576947399835656)) (node (node (lf 88859811120682653817520134) (lf 8707854109065387671632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7852433491) (lf 89620667170844) (lf 891789696731316236))) (node (node (node (lf 13221601413) (lf 846770192460890148) (lf 13221601413) (lf 13221601413)) (lf 4362477609) (lf 7315693637) (lf 10469507100)) (node (node (lf 13892706439) (lf 1044926379994775590) (lf 13892706439) (lf 13892706439)) (lf 103916399648923) (lf 8121032761) (lf 983116)) (node (node (lf 12550627475) (lf 1098993765584617520) (lf 12550627475) (lf 12550627475)) (lf 99740291179273090748661770) (lf 3162439) (lf 7748434226463977652232)) (node (lf 57727649128487) (lf 121510330785941) (lf 819734300642705424) (lf 7453331359479384997900))) (node (node (node (lf 9740061023700435124228) (lf 127550328537124) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 64324987412501) (lf 15638257831) (lf 963862685005905960)) (node (node (lf 720655664502898824) (lf 6936804527508742930474) (lf 720655664502898824) (lf 720655664502898824)) (lf 4094074909) (lf 3350935) (lf 630578717843881992)) (node (node (lf 8117414157133615939732) (lf 9003001997752602951730) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 59929625501773) (lf 3342675) (lf 666609713080860684)) (node (lf 128105521160329) (lf 14430126230) (lf 819734302119346192) (lf 801722100888141844))) (node (node (node (lf 11476770955) (lf 936849882931986468) (lf 11476770955) (lf 11476770955)) (lf 101167352135830) (lf 15772246187) (lf 100059853537332)) (node (node (lf 14161240211) (lf 846777889042399280) (lf 14161240211) (lf 14161240211)) (lf 11806208975238779568160) (lf 3260709) (lf 74770012209160)) (node (node (lf 6510092321) (lf 8560199080687033729084) (lf 6510092321) (lf 6510092321)) (lf 44535523155985) (lf 3178869) (lf 990868890009763852)) (node (lf 4094042155) (lf 120410617757850) (lf 92363272028184) (lf 936830091722620948))))) (node (node (node (node (node (lf 155655) (lf 7305712375291212873748) (lf 155655) (lf 155655)) (lf 7315218469) (lf 68725718491165) (lf 100059182432280)) (node (node (lf 7453250302387237781643) (lf 891816085010481188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339772813353) (lf 1941737) (lf 8322023476)) (node (node (lf 83417800140907063963435012) (lf 1044936275599491120) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 614467) (lf 3309863) (lf 909801896485879816)) (node (node (lf 417827) (lf 8707809062073997606972) (lf 417827) (lf 417827)) (lf 14027448465) (lf 3187075) (lf 8560036924712169029644))) (node (node (node (lf 4630585349) (lf 9003074038853966594068) (lf 4630585349) (lf 4630585349)) (lf 26941189349415) (lf 1990887) (lf 786456)) (node (node (lf 85771571798148) (lf 1044949469739221028) (lf 85771571798148) (lf 85771571798148)) (lf 66524816023593) (lf 112434676543674628493180980) (lf 12483264570)) (node (node (lf 14429905047) (lf 1098986069003108400) (lf 14429905047) (lf 14429905047)) (lf 56630687948871) (lf 3375425) (lf 8560054936911655288840)) (node (lf 100617059360903) (lf 6241820741) (lf 100066497855542) (lf 1062926485121531916))) (node (node (node (lf 9597689991) (lf 1044928579017981988) (lf 9597689991) (lf 9597689991)) (lf 92487031319405306755432466) (lf 15906709733) (lf 7600842277067709333544)) (node (node (lf 44531361882121) (lf 828755793683021866) (lf 44531361882121) (lf 44531361882121)) (lf 103366643761306) (lf 14020088513050675216444) (lf 14228062292)) (node (node (lf 51129237020685) (lf 1099008059235991600) (lf 51129237020685) (lf 51129237020685)) (lf 8634058124478159274122) (lf 3162443) (lf 8707691939896383438856)) (node (lf 57727649128485) (lf 121510330671253) (lf 756683906530738192) (lf 7453367388276404027404))) (node (node (node (lf 92918464454789) (lf 882803388063301668) (lf 92918464454789) (lf 92918464454789)) (lf 33538661720085) (lf 1621361843598311464) (lf 11275075624)) (node (node (lf 1204243) (lf 8560136020396645777450) (lf 1204243) (lf 1204243)) (lf 12685099164) (lf 3457297) (lf 8559919828922833928200)) (node (node (lf 1319055) (lf 8707709980683172020280) (lf 1319055) (lf 1319055)) (lf 59928551661581) (lf 3514795) (lf 9002677717688710758412)) (node (lf 1400875) (lf 6510272537) (lf 79172890787856) (lf 909808493555646484)))) (node (node (node (node (lf 1204357) (lf 8707664924895688933396) (lf 1204357) (lf 1204357)) (lf 4094042149) (lf 794719) (lf 100059853537304)) (node (node (lf 42333143932939) (lf 990895278289027108) (lf 42333143932939) (lf 42333143932939)) (lf 35737953558553) (lf 15839592656) (lf 983092)) (node (node (lf 117108525670547) (lf 891816085010481200) (lf 117108525670547) (lf 117108525670547)) (lf 1663171) (lf 3440941) (lf 1062924286098178056)) (node (node (lf 3557105701) (lf 9003056046445689634876) (lf 3557105701) (lf 3557105701)) (lf 102157552558725185994768402) (lf 3416479) (lf 7674611223571009454092))) (node (node (node (lf 2483200005) (lf 846767993437601828) (lf 2483200005) (lf 2483200005)) (lf 11745444006) (lf 8929278100447367282850) (lf 6443073560)) (node (node (lf 9731956875) (lf 1062977062656868388) (lf 9731956875) (lf 9731956875)) (lf 1515702) (lf 134706416615636) (lf 983104)) (node (node (lf 3825410069) (lf 990902974870536240) (lf 3825410069) (lf 3825410069)) (lf 12027664488512300269574) (lf 3506497) (lf 828737101985349640)) (node (lf 8486322024707295297670) (lf 7852433429) (lf 10939760704) (lf 6936804511016068513804))) (node (node (node (lf 11208351879) (lf 103358119936036) (lf 11208351879) (lf 11208351879)) (lf 1089973376620322978) (lf 15906676933) (lf 819747495453573160)) (node (node (lf 82209907429036952849072140) (lf 909820588183650346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094124061) (lf 3187075) (lf 1015904)) (node (node (lf 88521223348365) (lf 9002902918560800620594) (lf 88521223348365) (lf 88521223348365)) (lf 51132458688581) (lf 3244369) (lf 8707709954294892953608)) (node (lf 31339370061833) (lf 1098999269653364884) (lf 756683908678221840) (lf 8707773006888699510796))) (node (node (node (lf 92368641532038) (lf 945853783786012708) (lf 92368641532038) (lf 92368641532038)) (lf 1499191) (lf 128108541542568) (lf 11677368366)) (node (node (lf 10134659219) (lf 9003074050948594499626) (lf 10134659219) (lf 10134659219)) (lf 532543) (lf 3277077) (lf 6272559592575707807752)) (node (node (lf 1318945) (lf 7674728343549600366652) (lf 1318945) (lf 1318945)) (lf 114912858300615) (lf 3342691) (lf 801717702841630732)) (node (lf 129205167055019) (lf 8120868889) (lf 117657408552976) (lf 1098959680723779604)))) (node (node (node (node (lf 1204363) (lf 8707709960891962720276) (lf 1204363) (lf 1204363)) (lf 7315365937) (lf 942183) (lf 524312)) (node (node (lf 5167620109) (lf 909834881834975268) (lf 5167620109) (lf 5167620109)) (lf 66524279136281) (lf 16443662547) (lf 100062001102902)) (node (node (lf 116558232961156) (lf 1044938474622779440) (lf 116558232961156) (lf 116558232961156)) (lf 11953940561512599404548) (lf 3162419) (lf 7674593206973476683784)) (node (node (lf 56628003266567) (lf 8707800059272789360708) (lf 56628003266567) (lf 56628003266567)) (lf 8929206032956583854226) (lf 1335320) (lf 828739301008605196))) (node (node (node (lf 10000343173) (lf 93461709930532) (lf 10000343173) (lf 10000343173)) (lf 4362477615) (lf 7047258181) (lf 756690507627036700)) (node (node (lf 11745222795) (lf 846767993437683750) (lf 11745222795) (lf 11745222795)) (lf 1531963) (lf 8121131113) (lf 13825065036)) (node (node (lf 10537361547) (lf 1044949469739221040) (lf 10537361547) (lf 10537361547)) (lf 1035941177349128326) (lf 3260741) (lf 1062924286098276360)) (node (lf 57727112241189) (lf 64327135043605) (lf 1597536) (lf 9002839847275296391180))) (node (node (node (lf 13356032135) (lf 114354578391076) (lf 13356032135) (lf 13356032135)) (lf 33538661834773) (lf 7047274535) (lf 11274813480)) (node (node (lf 88520417976457) (lf 1098971775351783466) (lf 88520417976457) (lf 88520417976457)) (lf 4362575901) (lf 3285391) (lf 8053850188)) (node (node (lf 121506572181645) (lf 8117513246216660074546) (lf 121506572181645) (lf 121506572181645)) (lf 51132727140421) (lf 3227987) (lf 8560226073697495678984)) (node (lf 101716168335497) (lf 5839151175) (lf 9664102416) (lf 9003056020057410568204))) (node (node (node (lf 5033517067) (lf 1098976173398310948) (lf 5033517067) (lf 5033517067)) (lf 101717107859607) (lf 7181262891) (lf 11677728814)) (node (node (lf 12013723795) (lf 945853783786012720) (lf 12013723795) (lf 12013723795)) (lf 35738222010417) (lf 3490077) (lf 8707529810309797806088)) (node (node (lf 4362346521) (lf 7674737350748855124028) (lf 4362346521) (lf 4362346521)) (lf 113813011087502) (lf 3342697) (lf 891789696731217932)) (node (lf 1053937981793255562) (lf 121510733439179) (lf 9664692240) (lf 828743699055116308)))) (node (node (node (node (lf 1089541) (lf 8707754996888236507156) (lf 1089541) (lf 1089541)) (lf 7315169293) (lf 1925349) (lf 622616)) (node (node (lf 702640716170477700) (lf 1062958370958917668) (lf 702640716170477700) (lf 702640716170477700)) (lf 31339638497305) (lf 68727597867093) (lf 12214796342)) (node (node (lf 12282159251) (lf 936856480001851440) (lf 12282159251) (lf 12282159251)) (lf 116561454579844) (lf 3424567) (lf 6789167505832317108232)) (node (lf 100617059377319) (lf 5704933397) (lf 89620667662364) (lf 909804095509233676))) (node (node (node (lf 13221666949) (lf 882798990016725028) (lf 13221666949) (lf 13221666949)) (lf 3288670225) (lf 7315693605) (lf 10469605404)) (node (node (lf 13892968591) (lf 8560118003799113007142) (lf 13892968591) (lf 13892968591)) (lf 103916399583387) (lf 8389615707) (lf 1015884)) (node (node (lf 12550627467) (lf 1062970465587003440) (lf 12550627467) (lf 12550627467)) (lf 99740291233316286277107722) (lf 3211591) (lf 8117369107938839773192)) (node (lf 31338833174537) (lf 134704470319301) (lf 79169132363792) (lf 7674692288364302270476))) (node (node (node (lf 9740061028098481635332) (lf 129749620228132) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 33538930286613) (lf 15503777959) (lf 92365419708456)) (node (node (lf 936828446616682632) (lf 7231970447087142141994) (lf 936828446616682632) (lf 936828446616682632)) (lf 8389107765) (lf 3178761) (lf 6936606350433440595976)) (node (node (lf 221199) (lf 9003056040948131495986) (lf 221199) (lf 221199)) (lf 51132727140365) (lf 3318163) (lf 666609713886167052)) (node (lf 101166412513416) (lf 14430027926) (lf 819734305072136208) (lf 828743699055018004))) (node (node (node (lf 13624254603) (lf 1044936275599491108) (lf 13624254603) (lf 13624254603)) (lf 101167352037526) (lf 1941613) (lf 100063611633716)) (node (node (lf 14161436819) (lf 882806686598234160) (lf 14161436819) (lf 14161436819)) (lf 11806208975238779502624) (lf 3309861) (lf 801715503818375176)) (node (node (lf 10805813393) (lf 8707773033276978577468) (lf 10805813393) (lf 10805813393)) (lf 53331750412305) (lf 3277173) (lf 1044912086343516172)) (node (lf 3288686605) (lf 68725987057755) (lf 11274616856) (lf 990873288056373268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7453286327881157722132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4093992973) (lf 121510733455517) (lf 4295393304)) (node (node (lf 1155085) (lf 909830483788398628) (lf 1155085) (lf 1155085)) (lf 31339772813337) (lf 15906709713) (lf 622644)) (node (node (lf 83418980732527781374738436) (lf 1062950674377408560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 680003) (lf 3326247) (lf 936823494652755976)) (node (node (lf 1368227) (lf 8560280145480326545468) (lf 1368227) (lf 1368227)) (lf 14027440272) (lf 3219847) (lf 765688905688498188))) (node (node (node (lf 1409392645) (lf 765703198936973348) (lf 1409392645) (lf 1409392645)) (lf 91276186993368266130636814) (lf 1892515) (lf 983064)) (node (node (lf 1171471) (lf 1062963868517138468) (lf 1171471) (lf 1171471)) (lf 66524816023577) (lf 134706416615636) (lf 622656)) (node (node (lf 963870385950048390) (lf 936857579513495600) (lf 963870385950048390) (lf 963870385950048390)) (lf 56630151012359) (lf 3408193) (lf 8707628889501600137224)) (node (lf 127005875364007) (lf 7852499029) (lf 102265520652346) (lf 1098955282677366796))) (node (node (node (lf 10134560903) (lf 1062942977795899428) (lf 10134560903) (lf 10134560903)) (lf 102816619585683) (lf 16443580645) (lf 819747494782468136)) (node (node (lf 44533509398541) (lf 846770192460939306) (lf 44533509398541) (lf 44533509398541)) (lf 102816283967642) (lf 14020088513050138345532) (lf 14362083414)) (node (node (lf 85837127663781805736280076) (lf 8707709977384637136946) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535388921925) (lf 3244363) (lf 7231970428395444469768)) (node (lf 31338833158153) (lf 134705007206549) (lf 92368640737296) (lf 7674728317161321299980))) (node (node (node (lf 756683911430455428) (lf 891810587452260388) (lf 756683911430455428) (lf 756683911430455428)) (lf 64325524299813) (lf 1621361843598295080) (lf 11275272232)) (node (node (lf 3422724115) (lf 8707709972986590625834) (lf 3422724115) (lf 3422724115)) (lf 12685099164) (lf 3490065) (lf 8707493781512778776584)) (node (node (lf 1269903) (lf 9002857885863061717048) (lf 1269903) (lf 1269903)) (lf 59929625468941) (lf 3162467) (lf 747674506507878412)) (node (lf 3959808043) (lf 8120885273) (lf 9664299024) (lf 936830091722522644)))) (node (node (node (node (lf 1335429) (lf 8707691946493453205524) (lf 1335429) (lf 1335429)) (lf 3288637453) (lf 12986944728738600452128) (lf 100060658843672)) (node (node (lf 1946296333) (lf 1044938474622779428) (lf 1946296333) (lf 1946296333)) (lf 66524816023607) (lf 7852679251) (lf 1015860)) (node (node (lf 117108525670533) (lf 909830483788398640) (lf 117108525670533) (lf 117108525670533)) (lf 1728707) (lf 3457325) (lf 1098953083654012936)) (node (node (lf 88255274414891845003001860) (lf 9003074060844199149628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 102158438002440724053245970) (lf 3383707) (lf 8707628891700623392780))) (node (node (node (lf 4630683653) (lf 936839987327189028) (lf 4630683653) (lf 4630683653)) (lf 11745443982) (lf 1876069) (lf 8053686296)) (node (node (lf 9731956871) (lf 1099005860212703268) (lf 9731956871) (lf 9731956871)) (lf 12416630952) (lf 134706416615636) (lf 1015872)) (node (node (lf 3825410057) (lf 1062960569982206000) (lf 3825410057) (lf 3825410057)) (lf 12027736546106338197510) (lf 3178821) (lf 846751500763267080)) (node (lf 1384489) (lf 64327672045637) (lf 622627) (lf 7231952416195958210572))) (node (node (node (lf 13355835527) (lf 107756703318052) (lf 13355835527) (lf 13355835527)) (lf 1089971177395601554) (lf 16443547845) (lf 819747499211669544)) (node (node (lf 82209907429036952849072136) (lf 936842186350526506) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8389107771) (lf 3195139) (lf 1015928)) (node (node (lf 103914654638229) (lf 8117477217419641045042) (lf 103914654638229) (lf 103914654638229)) (lf 59928551710789) (lf 3342673) (lf 8707754990291166740488)) (node (lf 57728186064937) (lf 1098995421161226388) (lf 756683910288834576) (lf 8117504218126684389388))) (node (node (node (lf 92368641532036) (lf 990889780730806308) (lf 92368641532036) (lf 92368641532036)) (lf 93696104730989123407757334) (lf 1925227) (lf 11677466670)) (node (node (lf 10403094675) (lf 846774590507466800) (lf 10403094675) (lf 10403094675)) (lf 516155) (lf 3293461) (lf 666607514862911496)) (node (node (lf 2214830097) (lf 8560172059089269456956) (lf 2214830097) (lf 2214830097)) (lf 114363102478534) (lf 3178857) (lf 828739301008506892)) (node (lf 129205167022219) (lf 8120967193) (lf 119856431841296) (lf 6936741465019331723284)))) (node (node (node (node (lf 1335435) (lf 9002857866071852417044) (lf 1335435) (lf 1335435)) (lf 7315267597) (lf 942115) (lf 5100797976)) (node (node (lf 86321394720907) (lf 1044942872669356068) (lf 86321394720907) (lf 86321394720907)) (lf 35737953542185) (lf 16443662515) (lf 100063611715638)) (node (node (lf 954848892909928580) (lf 1062952873400696880) (lf 954848892909928580) (lf 954848892909928580)) (lf 11953940565910645915652) (lf 3309875) (lf 8560036922513145774088)) (node (node (lf 56628540137479) (lf 8707854102468317904964) (lf 56628540137479) (lf 56628540137479)) (lf 1744981) (lf 1597464) (lf 846753699786522636))) (node (node (node (lf 13221568645) (lf 801734195516096548) (lf 13221568645) (lf 13221568645)) (lf 3288719377) (lf 7047258149) (lf 95667980976156)) (node (node (lf 13892706443) (lf 891803990382477350) (lf 13892706443) (lf 13892706443)) (lf 94905178124558541550600218) (lf 66528306077753) (lf 14227767372)) (node (node (lf 12550643867) (lf 1062963868517138480) (lf 12550643867) (lf 12550643867)) (lf 1035945575395639430) (lf 3293509) (lf 1098953083654111240)) (node (lf 31339370061863) (lf 121510330785989) (lf 1335416) (lf 7231970430594467725324))) (node (node (node (lf 1122313) (lf 115454224236580) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 6912794663) (lf 92364077531176)) (node (node (lf 114908697043081) (lf 6936777505910978658346) (lf 114908697043081) (lf 114908697043081)) (lf 8389140541) (lf 3318163) (lf 5460866824533992112136)) (node (node (lf 121508719730829) (lf 9002956961756329164850) (lf 121508719730829) (lf 121508719730829)) (lf 59928820162629) (lf 3277139) (lf 8707908112678497615880)) (node (lf 128105521160359) (lf 14430126278) (lf 819734301314039824) (lf 9003074034455920082956))) (node (node (node (lf 9597722763) (lf 846777889042399268) (lf 9597722763) (lf 9597722763)) (lf 100617327796375) (lf 15906726091) (lf 11677925422)) (node (node (lf 14161207443) (lf 1062947375842476080) (lf 14161207443) (lf 14161207443)) (lf 96716463925156082222497824) (lf 3178789) (lf 747672307484622856)) (node (node (lf 4362346513) (lf 8560181066288524214332) (lf 4362346513) (lf 4362346513)) (lf 1712209) (lf 3285391) (lf 909804095509135372)) (node (lf 1053944578863022218) (lf 120410684874907) (lf 92362466721816) (lf 846758097833033748)))) (node (node (node (node (lf 872488965) (lf 8707773011286746021908) (lf 872488965) (lf 872488965)) (lf 7315365901) (lf 1990885) (lf 13825064984)) (node (node (lf 79174300680324) (lf 1098987168514752548) (lf 79174300680324) (lf 79174300680324)) (lf 66524279119913) (lf 68727597867061) (lf 100063611813942)) (node (node (lf 14429642899) (lf 990899676335603760) (lf 14429642899) (lf 14429642899)) (lf 125357547602052) (lf 3359035) (lf 6936741458422261956616)) (node (lf 96218610196615) (lf 64327135158341) (lf 92369916002344) (lf 936825693676109836))) (node (node (node (lf 2617319431) (lf 891806189405683748) (lf 2617319431) (lf 2617319431)) (lf 4362477585) (lf 7852564549) (lf 10469769244)) (node (node (lf 7600842263877932630150) (lf 8707709970787567370278) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 846779546229620890) (lf 8389615675) (lf 13825212494)) (node (node (lf 14698373275) (lf 1098999263142838320) (lf 14698373275) (lf 14698373275)) (lf 1053962173398212802) (lf 3260743) (lf 8707664918298619166728)) (node (lf 57727112241161) (lf 117112149942421) (lf 9663873040) (lf 8560136003903971360780))) (node (node (node (lf 9740061028098951421958) (lf 134148203610148) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 31339638464533) (lf 66527500754985) (lf 92367030321192)) (node (node (lf 936836693155233932) (lf 7305757423382114566186) (lf 936836693155233932) (lf 936836693155233932)) (lf 8389107741) (lf 3211529) (lf 7305541231908302716936)) (node (node (lf 188431) (lf 9003074055346641010738) (lf 188431) (lf 188431)) (lf 59928820162573) (lf 3408225) (lf 6936642381429482881036)) (node (lf 127555698237606) (lf 118211594469526) (lf 9664200720) (lf 846758097832935444))) (node (node (node (lf 11476787339) (lf 1062950674377408548) (lf 11476787339) (lf 11476787339)) (lf 100617260679318) (lf 8389501035) (lf 12482723892)) (node (node (lf 7748434236364146507923) (lf 891813885987192880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11806208975238511067168) (lf 3326245) (lf 828737101985251336)) (node (node (lf 303139) (lf 8560226102284798001212) (lf 303139) (lf 303139)) (lf 53331750395921) (lf 3309941) (lf 1062926485121433612)) (node (lf 7315267627) (lf 68725987057741) (lf 92364077334552) (lf 1062930883168043028))))))
set_option maxRecDepth 524288 in
private def p15603 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x79c46344f986a2248a195c4d109f108e6054823901990ade201832a826304c425f82b693c311e40f9478d841e1e322b5c56b0a4d275e01d831c93ab13fc29c49d18ef21e340fc879e939f107c12749cb807202724e3c29f0c3603324e2c21d0f1926ee02481a88b030ffc240858106551f3e22d81a88c9f117419b461b89ce14b2309c0b1045d158e14f85630655181609881468b1f01f4051458d86ae1e622c5c45908d9161e30d86128b0b112418d453589aa14d22c0c4c70ad6157a2bec1bf10b50116022804702d515e621f864e8aef213c21f885e8adb03f424c82508acb00e44dd455d830a275a2a4c30113a90596010816485db0bb44e5436186c21f3a149c0250c09087e10d821e85170a4c145452386022742207c3030a9110360bf89c4866300bc4e342ff85da0bfa0f4c18303d10cae206840e85e70c0c19542f186060cc2137c2f104dd066e0c0819a833306040cc422785e6089a19dc3050675063e0bf818e848b061412242fb85da0bea17cc2ed05f10bde17682f6862b0c0418a438f860e0e3a196c30306590cbe181832e87170c1c1c5438d860e0e3227ac56509e9139e2b284e6800f148c00345138a46144a27fc52309fd138e29184e28a33148c28c45598aba1562287c5790a1d15ae2c6858a8a171634285451b8b1e146a2b4c5770af915362c0854c8a8f16042a3454b8b0e152a2b3c5850acd0e462c283908aa316142a844198ad210622b3c567083113662b6841889a715ac20c400789b2001a267c4d3000d132e26780068723132c00342ef807a0f1419142b785de0ada19ec30506790c86183839086130c241904683830e1a0a4cec3091339270e18789e08f8f11744e7430d861a1f1a4cdc30d1335269e18189c2863f0c2418f4119861204620f8c18903e107d60c481f483e706240f9431d86120c72191c30906450c6e184831a868b0c341a2433f861a0cfa078c18b01e106ae0c381aa835b061c0d641f7831207da125c18b0495093e0c5824e866f0c2c19b424d83160932128c18b04a10cd6185833486670c2c1994341861a0d021a1c30d06850e56187839492770c344d3460b8312182a28fc03b0a3d155e0c38556879300f41e4481981c201340d4469781e6045a2c1c02f062d14762c1851c8c9f128c18b85370afd19360738290817302e405a801a862f0c0418b461b87360eb41d488188c1b02c41184445888a11b2190c037064117e622d846c85270a4c30685fb051e17e2306c2a7052a1932149c2a905260a943064067809200d40334291860200bc08489db062d0a2e148828a8c27249440083a11275180602480668a13148c284429185220a8c146864e8523197c14886968517184c300828b0c35278607983948d0701240d54243830a090a10fc215043e1daa33ec57309c31574270467b8832066c26d856c8c1711ec04181f686270c04189460787ce0f943654605886a0c5a143c2870c0a181c33d82a70cf9181e14682950d051816143860b0c0a0a3c30349df850a12541e545378aba14da277c55d09dd277622584a893b714e4278c52309e112ae22e84aa93b302cc1b849d789220eb407381090486145607184e882cb04ac1d6810881c7161428a40dd81c6059406e49d5804a0c5402c89d389be14c24e8c0250629273e13884aa939b048c00d813302d514462c7851089e7163427940a590aa22e40d987308143028400580a48353061c0d4499b80fa0d02255c1870955265649b834f1255264e05e83708f8f01f41a1436186c226541b187d086c30d841b387c68f9f1f3c4cd83651325272e206817b1396103c2b1c52d0aca158a4e5c17b05fd272601c80ed00350c7e01e831e938f096c1da80e70215271621b818e9387115c02183309383016c4dfc4f909bf161c26f49bd80720442205c141081526ee04d8149029a05aa261c4c3094926e6092827a8a8b15142c2852e936f0044005806880330064005831e936b0e8c074810a936704941ed49b182161b5627d84ed8aee13b208cc03b063d044e08c800d022516262c48211041e1b9a2c4c6d9042e1c32037c07b013501b6037800900d903be18680ee8aaf116c0eb827500a206aa077c47b01060d02076c0ef01da05aa280c5570a0115c6184844d063d141e0c586d489b7136c28345418aba150229dc5850a891336266853a8ac314ec2abc5850add0f2618483c889ab13542ab4003800600042a4c453065d134626885708a7b134429e45038b0e140a1e4c44f0791147e1848449063d0f261e4832089cb0c2418f44d789ae1522258c5850a010fe62b0857909c9048e08f812300350486090811d003504e609c83f8895701540d542fd8a3e163c2c4429f85da0bf2078c0f1049d0a26031806500350a16258841f09550a0e142829b05060a5c327428585121a5c142865e85130a2414f864c850f26c414382a105121832143c9b10d2e0a1c30d49b185360a0c14c8612935f1e3c3c3821d11a51e3e108820f03f21e3a4d6c76b10ba082c41a49ab9162217c10b87809353087410887a68dab03c424b824e8da718bc36a83e50da5269e09a81390685269613882ac9347061c212824903591ea63d4877104b21f0a4d0c1370585267e026805102d5267601d832280532674014801f00461d6a014c99d0dd600a436b499d8042009c01686d88413082410a821b1069) (q (ReplayFast.packedGroup 6 0x2c00486210336102c19c87630eb608443ae4339883e1074217841b060e0e2c41287eb091e05fc0e584db103a010435b86bf08a613342b386d306720da41a0881e89b70cdc1e984eb09b62032275c1cb091e03ac316862a89b7086410188150fe2117e15c825087171074410821d0fda1f9c1c587e314e2227c3f2438b891e1adc1a987e506860d041f883690da614fc26a83d50715103e03984710ec1102e37a86eb043a1b5a0cdc41f083a10bc20d801d001a002c00480e90336123c207840b0e1a1b640a1870108be15442bd85030987096c37e8251094b0ae423fc20b0df1117e19083f10686227c382440b891e03a4183817f04d6130c373845f071e0c841e983f1066e0d0c36f86e108a611c41f984190dc613b420589b488bf09ac0bf855b09aa154427f857b081a1294251845f08fe1062261c26b0986156c27889b5012a1ada261c21d091e03a41c783d3066e0f543a7440f81d2107c217841b081e130c26d826b09f5136e24780e9085e136c344825b09d619ea344c821083a21ac34485530a7a1adc1a9886906820db41b488670da7114c020832e8d130c841f88343113e21a233dc57f0a05136e247887304b6136c2bf8a2c89b703a427544cb88a6296a261c41b0996136c0d781d3037e130c43f84e91065130e20f842f0286273c12881bf03a619ea0a1c2690986050c2bf84ef136919ee33d82710e85136e20d842f0996123c074841f0d1209a4131824f04a2136c2ad8575071e0f4c19b8a57110a227415c820b107d136e13684db09be19ec138887f10ee082c15c88388cf720cc105882d0572209a281c48f1459132e1358688881f132c20744fb8396063c27e84eb89de0592265c307091e132c34444e984e206aa26fc45513fd132e135826904c6093c128877f0ee21dbc136827105721d9c3b4818108aa06fc01f84730cf5103e207825b04d61db2207c40f03a2072c3b5440f891e03a4095810909d213ac276855109be13ec1c7840d07a60cdc52387748337107c217801d001a066c3c086e90396103c36987aa881f03a43c081cb0fae103c51c818e881f099412887c3057208143c8419b81d2107c00e800d060e103c458875902fe072c51a896b1152257c3448265049e09444c7826d04e20ae446188ed08aa00fc038819b0a06132a454c1cb003a1b4a207c40f11470874387440f80160874207489f86a61ada207c82101d2107435b88a906a6228c1a1834114e20fc41b4889f07aa010420785bd071920861af86b68ec30d4c19d46e584e2093a310c62110421fa410e87608c43188409587570e1608743724a71883a106c1b6833500220d02537c015014529b601889c894d71104248818f0486038c27b429f82e20a7a534c0eb09260c82533c477090512be22584ae94cb004404f409d802a0272531c00d002a027a261c3a3091e130a530c4a314bf0f9c1c74a5b8082296a52ec05b0cfa118a52dc36b065d2966096810894af114c23146d18da2063a52ac1530145294e34882950d592946130818e949f009418b89d300b5293621f826113db00c44f64a4b8846120a524c477133519361da864c948f010402e4a45896e1a32094c02d0252071c4df4a03885212a24f6c9ed031d1b4627e8537062918b6501838e8c57008c12c840c81f718b436880fb0c55290e23a833a948318bc51eca3d0d3d1b4e0958a228c5b0f4c36983e307ce18b251fc423068128f614682950d61042e219825b021516f626a853e8b7716ec14785bc947704ac02e4a2381ce095c5114a3989fa13bc095810882171244516408d89ee13f41c884ef011a042a501c55909f91afe26e809300b50dee50186bf06f617c251bc45d00aa06b251ac02d04be04a45114a3388ee0c32518c36d01dd28be1fa830c945b12d41d684a29457113c1e1899c9453112450e4a27870a0382089c155022512b622384ac895f12542574a2580f607c2511c1090daa1032510c02d02121b540c74a1f892603ac1c7411581e6045250ec03709c90c262278308938712544e14a1b870a0dca50cc2d305f5146e28d8524898f06240c3822c897f12fc2634a17889e04624dfc05d137e063a056c0ad015e006a30dc61b05fd04c616f81e702612856448874d0386245a509c1c710b5272622183168e871d0c4e4887d038624124e4c1d10396212a3a1c72d0e86071437f48ab80f606244e4480f8e8a04ac40744b3852a046e08d826f896609ba3d9c7b30f2a08443b747b3843a085c42546c78f66083c43f46078c4a181c36346c99426189a1efc12507bd188e45586c907de188a455c3e307ca189a07dc3ef0da503de07d80f702d5160625f85808d8b085c45543eb87d61b12509c3e90c41284600480110145283e0eb846c941b11ac24649a3826e05aa13bc9a304ed13ce27981f4941702f41b94a09909a1e5c10188c6829f053c0764a0780f6281623c81f48d830de43604a0386f20dfc2f443f9856e0fe40664a0187260f6a4ffc03f03351cde12c873693fb00d403449fb824a0f724fcc0bd046127de4c9860b13eb02f411749f389a214c24f8c16701c127be01b831c89e711ec1b8414789e6051a2b1c17b0ac526564ca891c853f0a7c0a384f50a5927b64ea831693d724dc10d885493d30694123801a826b02644e64133826604d400d49e7827605aa13bc277049d279609b82c493c7) (ReplayFast.packedGroup 6 0x5a406d467d8cfa016a370c0410d7d02760a9809d02211b7e0ab80a08d7f009435f46d78096188235fc05b13a6148a35bc49f0536259a16ec2dd0d5d1a26058817d01c119ee33d889506a61dca33dc365069e1dda327c07b013d061603981848c6705840b380da8c630b144f2813d01450ff6012803f065e0ff402d462d81ae15e6019809e892312442bc462b80960cd22d7c08d0629167e2cf821504261dfa2cfc771042e22422c1c66105be18ca2bfc0b104a305f406d4185830a09422bdc18b13d115a60bb89c6860b00ac182456784b229aa2aec02d144504a612f812884ef014413b455984b615722aac3a909d5102e21b840a8a3310d42c143eb87de0faa11cc1770471137e221851887730ee42574301837e137a15bc173056d0a4e18082928a8f0f044e1453f8166286a28cc0310629145e10681f911c914560b0816701bd142610681f911c5141e11a82330b3d140e17182c785d604dc16344fb886a148a27bc7430382073c38544ed87560c5a275c43f062d13661fa8342822f08c40f840ed81da045a09cc40702710e4e03d8077045d04e61c981388667014c19944d7809e05aa269c1cd03a6284a057c17d015e05aa267c0e708bd1316262895d04d6202a262c25904ae208a261c0b302d5129e24b84a6897b01ec0fb44a5851e0a3431844a381ce095c148447f892e1b92237c4970951117e01689b1031d10960e5843704be28d40028128881f054c4e5440b8396063a204c1d50d050ff625884dc87e710a420f8482879b01ec0fa4391807e26fa1b7c44d02310cfe21b81c508c50b961b582e4865f115401f81bf03310c9e23c81f6860b0d4418a4251860a0c9c075825086530124035432787e629a2192c2710a0d0bbe2278a1c85cb010c22b832e84a31354267424b8836292a122c44d05dd07a613f82ac832f276c083417b82f612f41fe82d3143215ac262419584d6063a0c9c477067d06060258332828b061c0ef414380aa193a084c0e70922096c0848515048902364f984628117023401b803d0dd6102c275808b028609a4380862d0632002c1c483cd03021c141a1840705ca12940a24181806e00f4375814304c61bfc13487010c5a03a42478319003a0034004830700e6064c2ad855509aa14642a384830e1a10e4238840f032a06040c186f70df209c427d824a832b0da400381950831064e01b803d0dd6050c134870101d2123c18c800d08be1094261814589061c320a1c037007a1bac074848f072e002c00481430e1a05142ac84d706420e3c1f883d306861c1420783d506d2159a0a2c03702861c3421c803d0dd603a42478397003a002c00483070afe128c0a2870b03261c140cb838f08be0f5422c8702832f0d4c23880730aaa13542a3840f06d216bc26784d3032b11441938502832703a4247839706820d0c1f883210ab613c44da810907de1ae41af80910e0e0e142f84143806e00f4375848f028615fc3158145886628b20a1c037007a1bac074848f072e00742778559136a0c840a0814507e21024384408d843a023410c808b063200dc00584830cf613b43a6408d803a0234205844109d60e5c0a1826b0116123c18c8037001608741018193094615ec2bf855109de0e3c4da8109012a0f9435c4193872e09ac24781930a2e065424182450cf60ad40fb41958e7e136c38d419389de156452f810882ff010c0cc4143806e00f410786ee811b022c01b803d001603ac074808d0de1042e22d84e8811b086410186f309da1bb2045c037007a022c074808c811700dc01e808b011b1bac10e86f5040611e4376408b89d6102c23f842308de123c1cb8319006e007400483070116061412d808d0e0a01cc22f855b0aaa13542a884f10a32001c2a3857b0212090c096810b0dfe1c2c0a184390e1a121c383834b0a7e0cea0a1c42308de10640cb8a0f0ded023610e80370406083c39a803708f21c62045c08b032a11041358037028605fc23f842308de123c1cb8319003a0024183855b09b20e3c1e983370326114c1948325011a063c10181af08da1d5c23c8724811b13dc04683910d6a01cc1b78753090e1d420c9c00908460f4c19b80370e9e11e41018722811700740ca8441072e09ac01b814302fe11bc247830709e213fc4da8109031e080c107808b000e064c20c856909aa29820c9c1af08460c6401b8009032604b40f482510e3613a4388425189b61cd20f4c71d09b61d120cac037028605fc23f842308de123c1cb801d001a0c1c38687050dfa11e403986f908be156c2ac84f10a12001c34484d3032a1bfc1318a58832b10a42378251049e0ad413881e9032a1bda344c4330c571214385445f872e00dc004862b071d05fe0bf81830e1a11e437c41438416007421c8143085200dc006821d0df21bf422f870088ff11fc01b847708f619ee10e82030e4d11fe01b847b08ee11fa315c3d307aa18aa316c62d04b2096c375462d8de209ac37e447f88fe1c32315c3370e05102e01b870f063218ac20587588c5700dc451462188b20cd22b3c3330e0514fe1b4836b0a070cd438144fb856a0ae437e825b048913b615c81f689d70c6418d44db88f2120a205c203090611e4394438b88ee0d0219cc47b06850c6601d8037007a113c22683190892066c1ce833907160e6c412438b843a0e6c3f6433987361d920cdc01d001a))) (q (q (ReplayFast.packedGroup 6 0x151a3f6c3d109b20f3a3f4c125137209fc3e5c19d05651ad601a86b484fb0acc13e435d802e27ea1adc25b10bd090e1ae835b0f9503ae0758242885710ac21084828fa70d5c3e947278c36252412b881a8a8b0dac2a2411d823a1c9c13d458b8892162a3f3c36d06811f4e188836106b20d543e94019883a00622a2c3470a8a137a3f2c07b007229523f1c7db10ea21b407483a30fc3123c19040bd855202f400b47c5889e0c6a2dec37302d20f721fdca1d01b90c8e09f83fa807b00f4191432d8b7a0cb238bc1c914a101de03b807d06e1153e02d84e30a9d1ad6079801a8baf113418f4493878a1c2a121c49304850df62eb837b0d720df435a433981060ce236ac385016208c400bc0550da9003e0078017013d1c4e4cf81ac8c37186c135825910051b5622e83348c371f8412d88648a9b108c20e846c816b03bc05a83408a6724f449683530f4102d605a822e8943188422c804f00aa08c224ec45b035501862a6853280bf075c2fc400180c2000402f42dd89421274347418f828608c205cc4c7003602e40248230819b186c0664105805a063c36a810485a30b4434082d70d1d0b4616882dc875f0ebc48f893f076a1ff2385c03d06391b46020843103a219f2358c7a304062342276c02109d90c1621a830484ef03d413b462f89661c5a1ddc4430e2505560aa83ba8aab00942aa440b8046102a154c45d0e150a461ac8290854b1b441ab835f06921f12148c291054a18bc35842a5854a0aa430b47cd897212ec4a1462f854618ba3acc0d709191c5e4d68717135e080c3d246d18da20d2c1ac89908da31f2c1a387cc8bff113450e449191160e7c44943b3888600c436843b1805612420dac1b512290ebe1d88801075e1fe21d8c3b3076224920dac84d036a22d22bec5ff0af91cce399820513891cce3bc820b10851c5e4d68205135d1bde03a8a428cd7220c1a8888687fb08941fe45ff8eb21c5c37b42918bfe19ac153865683a703a41d08290837b1ccc0e981bd038e20c2399c733105606fc43e4733839606cc45e4713887610d44564697886e10f422189988aef15dc220844312490ff60df83fc877700e41dd86968afb15f439987130df515f63f1857d10511f8e0e581b311751f5639981c90df51f460068a6e8e27072c0da87128a8b151419d4645846a19123d5c7350df6081438c4791926e0814467478f91a22454100885a8f130f5c0b080e10986013a333c7890d751996333866507de17f2370c43b0dc11c7609586a08e37008c4e0818e8d43148c012871a8c731d344c5889112e2009427d89d50815189638e82110fa2083c38e461190aa08743cf420984121842252c34906ae246a166c4a50c760b3435142098412234c100885c8c23231c48b82051099129616a82cb0c710fb625286a1054e18421f5c3eb07da1892307c28f054e183a2b3c0e70acd1646153828f0b211e261f7861c8d43129435045e187c617821efc56d07bd1e060f1827503c11c4602485c08b6f16dc30a45dd85321ab22ebc37b0bcd170601980688b7717042dd82a7052a175a2e0c5e50b820a342ee45b785421a021bcc3790c4904f609e87108b6709ec0ea827e8b2b16dc2ca83ef0b6507a60ea81e881f3062c07c82888eff0a1c0b1c9fb0c0d036e0b180da87af058c1eb462387ba181e31186068eef18543bac6ad07de1aaa3b2c3eb0c0d1ade153829b0c111a161a7860588761afa169c2d30d6d148603c807702d5013e02783348a13052405144958c2a08d4301416182c227c21e5c3cb07a2125425444f58d561d9435344bf8a1222240fd884285fb0dac35442db85b60b7c34242fb82c60bea098c40302620bf4290821709ea181217ec2df02620bf425f471583fe20ea363c20f0f5915ae3d986c689931c540e1882e87af05a407042fb82d2037a16cc2d9099215ac17d430f861e0c2c1eb476383160c3c24c842c8e1300cc03544f789ee07343a142378cde08dc2ef46c98ec61b22361c07f03e90fb61f586c307da1b2a30fc7090ce90de630e83790c3d1dce00480110edb05f4051476586f21aa23b1c1f9042223aa3b0c2350c2908ce3b0823b046619ba3b0c643046a195238bc1c503621c5a3adc9bb10311d660e881b9038620c22e9c2350ba51d5e15c81f289671e3c2594753824a09fa2c0c3790b0116e61f785b88e8b083c3ea44c5898a1d143a988ae8eab1d543b781f90f111d5610781fd10711d4e12d826b10e11d4615987428e9f1d3c0e881c50e0d17ee1f785fa8c0b05cc16686048e9f22940e187548e8b13143f4473f83c2067415681e28e53010433ec67d14ad1c9e07c816a8e4709b41564721824a09f222bc02300621c820bfc45702fd150609588148333187435382a70d75010e22b80430a820662388c13b051108ae01987230066193c11544b389661c42392c8990efe0d4445046e980661ba2391c0b5013d1c7645382170ef11c2e02a81a88def1bdc0dd870a8e37274c0304711908e07f43bf432f88aa0cbc280c50108c512ce10b81ff0ed105d60ba84b28d93229c0ff884287d70fac364470f8cea180c384c3ef0ced1c1634583ef0c111c0e0fa86f38016004403546f1857209fa377c2b909791bb61a78522813b00e404e45418a0a15044d346e980f2052c051451b869e1b82259c4b30a360bea373c0c9149d1b8e22a846281b7) (ReplayFast.packedGroup 6 0x4ca09ec2bf027902b615f80ac8aa70afc4554549857e2732090c2bf0241048e15f812285130afc144401b857e006a2a1c54303f21e322a1c84303fa1de229ec9ab041e08443eb435b86b62122283c43b0a9113c6158828b061d13961bb87d289ab10dc38b44c78a0e12aa0bac28d02e9130e3c88854885b062421642df8f0e08043b541bb8b2213542d2418b89560b7c0f3818b031210ac0dd88e685bf131c25581890b4e08d42158208837706240c584ab03ce20ec108847d0411062e272818b03120b5c16f84c30376166a272c18b031216b427282cb05aa16a40dd859c89cb12ac2d682350312131c4f185a889ab0a341478598898f062c0c482c0898716b416785a68957131c2d0449382561572239c715112111663b881fd107511160fc820f0f1510b6215862e81f30afc05981250b66130c07c807901bd10662e785cb07c6173220ac45b03b21a0a1f2c0b3144d065e221843510b505c60178197062d05be0b9817102de178a1edc79d12360d9449743d58a761bda187c75506150816462884b040a241a185c8c51096080c3ca42bf8b6a0afc18785b0857f0f942cb429f838e041a148c23f011e0a7a0ddc137057d060621d86ec817b012c0dd806d030210b430684ab00d600dc36a801707b6105c0be845913ee02f415989b905720a442c1821305ea1dba148c771111221dc1488882817b11640dd80bd0c1a0bc618582f1071f0f542e6430b871e173a178c5b9047e17ea05ec4190376060425580bd085a131c379801707b61174185820d041e0844178841513ed0bc614089b90af60ae412480350f82200c178844504be1f0c52287be883306ec2558181083206ec255801707b610b40c08473091215aa239c9b913ee0ae410686c688b308ec3bb44398cf61c92216c22d017a08ba20cc7c70fd1105636a806c8303050c4fc818087a32054448826b131d0ede1e883ea85e71c1434642f188960eda030c061070106ee0dd806c842f0e1424641bb8cca012c3798709082a0aa4178820f03fa085c0dd82f2882f02cc1c280de882b012c22c86d7088a0e1438480b30de613cc25941bb940a209c0dd884485e310540d882f0882b1e140e28766804f186c01343db80961c2216cc40305b10f5611f865c877f08a44f38326877708fc32b43b7885a11e411743a988ee1fb41cac44b09050e3e11e823f0cbd0e362f2823b0b9d0e26099817d02d6037c04b812086db11e4309432d93f20cb21b3c41d14050d0e3a9834181fa26ca196c0ef04590c8612f831d8756041a08fc11f07b50c6634b83bb113210c444b4307860e20441d48816860f0eac1d6897286070d64015831485e70bcc0dd81c510650bce45681b111810bc60dd877c843f17842f1420b886a11542d7419b890612320c1c87d096a2202083c44313d9024649c83a91239022e059838506e1022623c84bc80e30b24038820d0b3d01c610f885d04321e9202cc8f904ae2002013c7271135001e1b28007043a2192003c367004e001c385831f078a11244ac402786ce009c003843107921c2c1e283bf12b601644aa4007800e08743ed405987aa114c25a839b00b2001417884cd0ade1182013c00706be0d4c1b380710112009c4a98493101102264028493129501c64a78493100d009e538836d09ca00240058a3f0669001e1a9835f004e002c003808709ca2034041807114e21cca038c21d10cd001e10e800680b3123c229843907aa12d41c7855309a21182003c0590872066c39c83b70606009c1cb835310da21a4074848f07aa001c041838f0dfa20dc26a8a29030611cc20c845310e101660cd87390786087443a402783360d4c1b382f3004e0edc4a7847b04162362013c321004e0c74436402781160bcc20e842303360e5c1a9836700e21394004800706320cd41b6894f07862542003c12b01d20c1c013804107aa024420b841505e2150c27884e3000e041c04480588633252c1e1894c80e3022c07482f303360e5c0138353091e08741968070812304ac074802700820f541c780910ab501c6434886708f620dc0c1807106310cb620e842309ca21a4004836d06690c861af832c86330c1c02083d5000e156c1c7408b83360d9c179841d06320edc1e18a1d0e76022c2724319943a1cf2179c2f303361ce41db836706a60c6418ec20f11e90bce179819b072e0d7c1a9836701d20c844a7895306860d0450e83f106d20db439e894b00820f5418e432186be0c84196c21d10d50c860cd839707860bcc272808b06420d4c10e88690fce219a190c0e906a6010410e886906860d041ea83f106d20c76196838c85e70d4c1b382f3043a0c6618c886c85e71124227810106be0d4c1c4821d10d221ac1a1834114e20fc41b4887110ce21b43f1845307aa0bcc2a9431b8aa20c8218cc86f09b221a20cdc19b001a0c720cdc6d3072a066a048c4f109c6041c048805883370c6402b810108fa021c2c2831b0f8a0c740cd821d10d90e5639c853d06a60e54406c21d10d11ce61b3821d10dd1b4e29e835306ce0eb41ce86d30e720e543e289508e731f144ad46d38f8a255a29ec41f06350fd61b486d286330d4c1b3831885e714f4179439587ea0e5218cc31b13de0c7420e873d0e72002c18c84d90e75202e0ce823087bf0f7c4dc48038ebe1fdc10787de8ffb277c254415982b628ac0ac47f187ea)) (q (ReplayFast.packedGroup 6 0x940e880f9097e058430d845d002e28dc3c4808b04e205f423b88630586163c0cd803908961f7c449833104b619fc345868f026219b2112c00b140e08dc06b84bf023e0dbc1a680f9044a07ec4228435046606bc0ea882708aa118c2b784cd066e14fc41f8a4905ca210219bc23300c600cc06880d501ae281c0c5841b0c620cd419b82cd00ee04d2112c00b140e047c07c883b0466075441682250e1d106e20d8423033516be443836b1109002e11b811f03de002c2b3c48901b9002e244811f08b216440058213140a01fc06f877902fa022c27a82d5046a18da005c11f08b22814005859101f21dc42b8866b11061bcc0d781d5105a11543b8802b08cb10d42d7445988b207ec109876886b717cc1f785be869b220c0fd883c83df223c109877c811b10d40468302823f03e410681f90422083c08f8237018207bc47387c10b220f344be8423083a10a402f846d117e06bc0ed874d007e147c4b884430e36293c35f8397069a12b44c4811307a10cfe28f897083df121408fc20d04220cfc4c5811f03de08dc06b874d004610dc50a80c104660e140f080170e5225e219fc1f9041a07bc50388e506de047c11b80d70e3e10dc0e28457018208cc1c281e1002e1ca446f41ef841a083c08f821109121f0208fc1ef023e281c246411f846e07bc10881f9041a03e447384bf11ca0dbc0e288dd006208cc19f81e1023e117400b8a370f12022c136827102fa11dc0cd88d70fa226f422587ef0ace23a219fc18b00ca075406880631166115419f85730a6e137c1a388e10b1e0afc15641ef841a083c3df8445046616443de80f9046e03740ea8783011607ba17ec3fb0f6d07be22a820d088a084410787c10b221eec19f856f099a0b940dbc7b9049618aa08fc1f9041a12fc472871f08ca237a08ec03f08aa297207cc611036e03e42c882370182047444381ef0e020bf45038891023e08cc0ee851f11060d3c04580170dc2221208fc11f03df03e42c88611023a221c11b81b706b60bf41e680d713b2108c444862b110a0dac0f7860285fb03e408e859f140a002c30887710b2215c433586a7046a19c208ec237018203e42c88611036e0d6c108811d05fa281c3a6897d0c9208cc0ee851f12e2110c045801712f2010435f8a4f02520d341cb881502262622324c11d023f078c119411d842208dc07c85910c2206dc0c582fd140e0f3403d80d501ae03444be89d9084607c44c0862b12f20dac3018063051204f408e80f7058605ac08f812685fb083c10886110f82121407c82110c22083c3e085910f7608dc1ad823303be022c00b87b909121ef417e823503f9191e019864e8c8b00cc02482468c07191432c4247879a01ec211824703e1174e1a3854e81f3174c30880f90e020d6c097876103f903e62e9861110760d6c07c8391105a08940fec66f0c060a9c33b40f98ba6184441d81fd0ee208dc06b888901aa07fc448836f110608cc0db888f03be186c07c81428c37221429f861b1492221a07cc01701f228da1eac02500b613741a383d48c370d1c21a8a5706d60f542b745d38c2207e410888e7090a18441ad81f911ca12ec33b82350d5908de11b823f0ba518461ad82f50b6f16dc35645fd8a42027a001c435068e0dac00183148bf7268c05142478316006c0d6813b048e0b0a0f7c07b03e20f340c5803300c604f416181ef050d0d6e1ad820d03f60854109883910fe281c3b741b786b607040db81cd039e20b43808391111d0d6e43b81f90422083c46d8965140e1eb202cc05906b5098e12f826310bd07be12381ef0035179642f89a9128916ae3128611126d168e3bd86c510b1164e42a879f043224420ddc1bb0b56164c14a85a2824f03d4093405984d601622f1c56b0bc50656220802d0329178e3d9890687b3048c1ec45e18fb21d7410e87fe89871b24261454393a2021c2a188550406233a133c26504ce20022e7c4d108210ef61de87c48b9b0a34153869e8b9702bc50844a58f3224741a5891a87f70fec246851f145203721fdc36f089a0fea163c995094a24bc1a3892285830b1c160456d889211b224cc2b90ad9118624482fa81fb03f424c86e4855f072c08340eb886a114c23040e39122038c12b894704e20aba071c02f062e14bc07182af04da09c407589468947110c25145b5931e0f441da8106855f075415745b383a211540464331876a0cc44ed84ea81db03b40a4816a8b6303642a945ad8b5a04bc09587dc8b5b1bfc09686ea85070a0c323868d051e1922269c28109a613dc3ea454f86d601042a783808b53014c19a45a780660ca21c8c04903b21f3a0d9c02303660e4214ec43f05390e2627183888b4b008c4e489d30b43008c01f81b300b9042e0eb810a853b096c32642978b420a7414b86148b4317f414c86548b3b0024532459b8cea0ffc33c459987fe0bb21d1c3a1074625c4515898e8b2f1d6c3b981a8885b111c237400f801e10b21fcc08f07f1135e37d87370e55096640087f304b21f62029c05309ad15a6047823f0ad11646041847b03e9161616a85628af708cc11f80b10b8d142615484679326005a232c1c5086e008c213c041019219f2210c427084211b203cc0790a110c8e4cd832287bf0f7c00b87208823119c20884648713008451d42bf857e0e222adc2bf0d6902e615f80b8826b0afc09a4133857e) (ReplayFast.packedGroup 6 0x1243a68a1501c6036436a89790082293c1cb810b007216c402880ec8217110c40a813f0252049a071c049142a1d34058816101c205f44c08443016201ec07189f706e601540518039102a0b0c190810b12c9038e060807b014603bc01c897d102a0d1c38e4049888602c403d80330092035405c855301ee20544c28167074207040718964801b0394108820d03f2000c473820f0f82002c111800d13f222fc0d8851f12e200c4323874d094225e40bf80430a0a138429b85a107c22722006c48b0019049e223805f12c900361148127142a1d344c0800d04b625c2006c0c9001a0d1c1aa80a112fa262404d847b061a182c49d813f080e0b0c22384a6801b110c03d83b30d42003404d8540824f00cc0ec860081cb002c072860d04220834001800b0446039445f820d0422262c21b81c503f2239c10787c1065e191c3a640e582ca084410681f90006239c0058229131610dc0e2820f0f8201ec0c58159024e25c401d815b01b2028c0a0811913ae285c20e8397097a04dc4cf85b1003620541e880e508bd056e01d876d01c1049e114898b038a049c0ad4079807201e2093c0d900f6049c04c818f00f316c403c899e831f205409f831d04be095c4b2894704e2125c126824f01ea268a093c0a30fa200e4093415b82b21d3406082291316071403d898102c203840be815b068e0d5405187d112fa262401c847b0c1628bc40a813f0586261424b83a1084a1b944b2415b86221d344c582230c7213ec29c85310a2613441208411053625943e582ac82b308a44c58437038a01ec0c58033009202e406a80e50aa603dc40a898502ce25c40518141026605640ad83d10746117a0b3c3a1020e038c12f896482cb08441068003041e1f040fc88e704b625c40058229131607140508a630136049e40a813f024e0c7209fc5b51029026e03d8565029a01442a9400d8136272c006881507a2049e12f825712ca11fc4a34003890a000a08fc1030af61952081c23b047a177a001c489000503c61da81b68007040c0018089001611e4078860d0462059c0b482c30906193c20f803303c2298c13e824e81e3002c081800300f6022423c820d0452106c241842f083e112c22680f1023e05943a5896f12fe263401180c9031e2924519836907e204fc161812706aa261c5178983073e123c18b86e70a5e001418d418f8e96008c4bf896f12f6119c1a3854f12ed059623c8483089a0224114841b023e01ec078844b085e063c4b6874712e603240fd80e102fa028c01c816483f712d42f9418f88f2120c22680890452106c08f807b01e2112c20f842f044600c40c78a0b03f603040b080e105a60b0a0fdc64f06fa00e43a4897501f2204a0c7c03108f2120c22680890452106c08f807b01e2112c20f842f0446119c519813f0586063c0fd80c101c20b4e0be80a30fa200e41838107062e14e429886e50a2613440f1824108220b4c33441fb814204e41f541b784d6041a093c4df0a62152c09380c1070206644d28960824f298c37281e30776172208fc07b031600cc024864f0146035409a82bf1342049c4d140f1835e07040e2811f12c600cc02484e91342028a001c485041a083c00187830362002c4fc82230f7e10dc22a8463065e15bc36e84b102fe06da001c485020611e4107820d00161efc0fd80030daa1ee421b81c503fe120c3db844b00620cac52b87ad0aea13fc20680f104e21ea2001c1fb041a083c3df810308f2037400181d50f5a0cac17e400383f60374106820f0f7a002c3df8437038a040c23c80bd14161ee452b856f0ae6133429b848301de11343dd80030f6d07ee106820f0f7e0714081847903fe1edc17286dd0906112c0fd87c285cb0834107810308f207fc3db82e503aa1eb4195c031038a120c22587c3096e1354195841085cb071417841ff889a120a0fdc555096a173c298419b81ea0b0a0b2c811032a09ac27e871b09de00140b2411f838a070c3a540f1883e112c3e187a904d603c43af410383f2083400589f5088a29244708613045a005c46f81030a2e121c25f836b0bd208fc354410386de23740188a4911c207142298465068e122447140f9806210dc52b85730aea138429b84ff148e0a4c081840a8017002c08f80f905ca167c0ff81fb042a211c2c883cd11420cdc211841d08da076c386805f106600fc0d7842909161c340cd88a6866f147c44c41ff823e0b942cf800b01f222440ff883b0b220f344438423083a11b402f81af03b620b4380803f046e030434283138a3e220a172c4850015066e064819a84b700ec327419b804a0d1c02d86bf09c610fc29c88b106260e5c256400b85a2047c005859f112207fc41d83cd083a1644443888f0862066c380823701820464441834f004a13ec36885b3110a20b410b80168337047c005859f033607ec10a88470eb2191a112c04500d1066e08f800b0b3e1d6408f800b0b3e22440ff8647107504c60fd8215108d002e112811f0016281c1b7834d046e030409881fb108a1be421a81d1004a08cc0f0819b070a005c394883e8337047c0fd86f903a203e425f8161084e20fc22e8a370f1209c40be82c3059904c6112811f0016281c1b7834d046e03044478701107610d40e8802507fa20b40988385002e1ca44424131823e0894380800b140e0dbc1a6888f046e030441d83fd105a)))) (q (q (ReplayFast.packedGroup 6 0x27e11f85b9071902563f683ea80d3198411f85d0804f009c116819d03421cfc204822f009a184c2e08287061d00de36686cf07de18a2013c00305c60ae439f80270462077c0b481e8804f000c17181ed0572027c39f81a1033a067c20485c1015a0fac241819d0e7e0684204819f0b8202b4225842f00d200d41cb8037035e0a1c04a8026813f1cfc058860d10160684204809f0eb202b204fc0b100060bac39f817d00ca0b8c0f681eb017203dc0a782b900c6088c2558133090603a422580e2804f027c2628027082215cc29b83170a3200c43ee410382f2160207fc35b0be1012634a80490d6503ae34886ad02361852074c44d09b50396097812d0de9038e07f83cf02461d92061c5cd052a1a4a05fc2bd02960b9a042c0850c0d02b6143856a813f027c10781070f5d027e43c88810ede0ec44304095812a12ec25c8745115d02560c1820f0f6212d43da4085844612ac0fb81230109020615e8081064d021615e816a80ff198c11d86a680b700fc0c24049852a1862021c07f017d010614480ad010900760fe82350039009609183328043062c09e82c4803f009421a8728803b294c30a400d811e18ea005c7bd018e030c3a440038016007c4fc801d001a0124075802104b601ec00182230206019c31681e10942010410a882d11061c04442817f0a0a14dc0c080ef110d0106010800d0016007c4fc8067003a0124075807b0c5a0784250810304b6000c111883311321c34012803f113a010c0bf850509c2291c02d823f07ce1ab200fc0490016007401080eb0452022404a8003001a096c00f8883112210ec03d810301420504316809b0e01007e10a80490006002c00e80eb0452008412d8089012a010403381d7003e21fa033c10305e1010610a810b0e2205040714021801602c411880490016007400680b101d601e404a838501de1b5406b80c10006019c3808891110a221c01080410da2223c28f8883069e04ac28340678092002c00e800d016203ac03c80950daa035c0608003042a1c3444e80210916019a041c1ab026604840b54067915a0744394842f02320c6200fc2f504ba1a02006c01d009203ac03d800d0066027c005860d00920074006848d03b2169a006c0e5003a0124075807b0006002c00689f9010608c4246811f094228342348067003e1c042d780c90bd10396024800311120854453408380161834006c0490006002c246800d0206019c3808889019217cc2ef85c7033a075c2ec828f10ed019e10a870d0106229a006c00b0d120124060848d003a000c085870111222224006831300c310ec1ab80610a45003602480eb00060da400b800c8093007400580490c1a08ac242804900160784306811f046101262448067003a002c1c98579072600cc05c80d50092184a033c485003a0dbc001800b07260b4438088831112223c01280c9086a07442138885002e0da44fb899313ea019c0f68a3306aa120c07283f1111a112c01c8a2f11261f7c44583b509d603a429a87e08217042c16d863a82170b5c16a864081db03b411f823d0cba197c1f1865a81db0e3420c823b043d007e23d8345003e0fdc23d860b003e1d8c16140eb800604c423940e386322264071870c81cb027c34480a281c722b40e8809a80f3036403c409b875604ac27681710a7200141c4409580061fac10a87de811301ec04d89ca80a30e4c01980b9009302241df813b0335007e03d847b0c160c8c1a2401d8006014400180490b3e121c0f7800b08b211e400f83950daa03041098885112610cc04a85710bfe007438081d10e51025600180490b3e121c0f7800b003e1b54109888508a60e1422c888301ca00ac353823b08c90126001859f090a000c024805185a21dc2024c00b003e18340018213111207bc28a80dd0182167c22c8051086a0d64181853109a2152c1c08369002e221402481af14ad02362c182d505ae18d2024c88508a610d41ac808d0606073c29888770a960ac41c082710b5e0b0c305401f8006167c242801f000612242cf401f8006007c109877900921b64041c0c90bea0b5c2ef406780c213ea024c003003e084c3bc800b0092282c1be4049801601244fc841b0c550126001801f042602f43bc81d50ede0bd42ef86ab06fe1a9a00fc003003e002c2cf848913f20df4444401f8006167c242800308b2002c3b8859f08f2012400f81ff1105007e38080c3111e074400f80671109007e21a8311003e010402d86bf09ba19ac26683f501dd019e1118067111210d418880c303a2064451888870cd60c1435085390a62144c26885c9033a176c12081750821019e21a80c303a20d6418186a10a6213442a5841107de0e0a024c0030b3e0124028c5ff11050126001888f08b2002c11487710b3e11e4015804911120144071888508a603ac1ba80830672019c2f3809506c6170c4468407072a136424885ea81d700ac188846501cb03bc33540e3805610d41888a31002e221c335836900e60c54297853b0676104c232406781261192028c00308b2167c0d780bd110a1dc4015843508f2019c3ef83ab062e14c426880eb096a0e544494049886a031c1ac83030a6213442a583810092295c44280bd033a07542dd887680930da40d780bd001b03bc2d7400380160034306800b001a0394108820d03f2000c473820f0f820cfc05880c10886) (q (ReplayFast.packedGroup 6 0x268c4d080f50035007e001806510b61bec428801f109d0196001821b12461cd44a0892901f21ffa031c84d122a1cbc4868437007f008c39440318062009c010801d018206bc001846903ae1834031848706de281c0b082c500ca025c166817d07ca1e24524806710521bec41a885110a6213c01f836b07a9019e0018201119a2324465871908ae174a032c0031222213445a872f121600fc2218a4f0d7e0e5c1aa83471226243c142811300fa11dc26c858680c700c40eb860d004e008400e81af000608242c8848b05a2030448888b5122e1cbc487803f0692181428f890a806300840f184850042078c23581dd004e00740d78003041200c40318065034606741238099021501960018063021605840be868901c9018e0608911109a23ec48b872f087a0464485835707661a8415085dc8063008424581e2804f008400e80b301b900860328063003a062c0d78003017202140688027091a0dbc03a81d50c1a281c3c78021055a0afc2c7808b00ce0b34488884d1216243c018834708c901d604280b9004e12341b780d101aa0194031801d0316000c0ef80510042020c15f858f0116005c1668911109a242c463890f00ea2432041c61301061232028c0510c89009e2428026812f000c42a8201119d009e0ec860d010a034406a8065003a062c001820900f6009c512408581720194031801d0316000c0388515015a11e404b808503aa183450289e10d86005416182bf022209244ee810b109a24643fb826b05e5021600e80b9017a01c40568485012e02140ef819d0b22022c06f40bd8006164a04bc2ad012d02b600180ad017a08641038834817b000c16f4097803a025a05cc01d01ae02ce2448070815b000c5044097850e021600188fb0f2a08644254071800601c44268797043a245a020c2eb05c6268c13b82c0803b0214020801d0c2602b40f181e1012e05841eb848d0b96092c0d682710a05025e04280ad03c2010430382eb030e025c0a580990246027a056c085091611a41eb860705d605f43c483dc810b010404280d7091a034406a8063017901d603a84750a89021624281db003a184c1c8804101a2035c06a806500c601fc26186070e4206ec05680770a92028a03fc003040901060428567008201fc20b40418b2a02cc00e808501860ab40ea82fb0a2a019430383eb068628040c98040816702e40ef801d0c26030c0a280b300060c2c06f854281670194031853f016628dc15f82ea81bf13d41bc82a703321b0436540c38912021205cc485010902d62528359068e1e72056c4f506f20a34153869c810b0074317406788a211542298335116d0076164800303ca007423e80ad010e281c110860d033a1434287851d0a560214033860d0502064405882c900061224070816d05ee03aa033c0ad003a021403381e2810b281c058807b08f2019406a8084815b00742b3801d015a11e40ea860d0eae122417d81e8815b019c0f180ad016202d403f80de816b122400e40ad80c6019c00e81df08f21d5c24482fb04f6020e12581ac80cf121400ec01d00ce02c440582ac80cf007430680670106078c00e860d0162202c2358067010606bc0018287120e212c21e80ad0d120baa056c72d01820e1408c86d501de23f447f851b1201020e0ec875880cf0074306806703ae075424680db0daa188a033c01d0162202c14385e2803b00742c8808b055a181c0b181251366005c24c827e800f1e4c00388f6803b0074033875903c5013e520804f0c1e185a033c01d03be178c2c8808b002e1dfa027c0c3147900762c8808b003a178c143804f0dae058a027c1dd002e058a00ec18900f6289400e806501aa0344013c0b90c0d007651282b9057a077424582eb07ae05f413d80e48007009c2428003003a019a001c083004e000c0ec89f9015a007402740ad845a0074323404f870e00741be86248007020c01384690006075c11889f9009d000e00180b5015a1622001c0270106000c0eb89f908d208c4027c04f02c60ab2001c083000600741c9840f01c602d600e8615047e16fa056c12f0ad5020e11b801d804e121400e407f82fa0baa00ec083003a02b404180f7004e183422d801d08da11242a680dd0b120e1405a807f0872070c3324045808a1c22041c0f70162007426380270006040c0be809702960264118845b133e020a081c2eb000503de00e823281db1ba40b040e98cce1ae2072c45b0e25038e2d6821101ca203a05fc34113710076013801d0a3e11ac00182eb0006055c0a987fd076d007600e80dd0916009a00ec02700c6076430680bf09661644045862103b600742b540bf890a009a00ec163003902f630380bf05d5009e01380bd0eea08d430f40bf812e10ac09a40bd804e125205cc13d024605aa04fc0d901a605aa034c4370209009e03480270c26019a040c099010501a6013809f010201a4056c0ad017a058a056c2b1051615aa04fc0ad00d2000c058825105d501a60018081017e01ec24680270c5a02e404f80a102a2038c4fc82310afa01a40b486f081c7009c114816b024a03b204fc027091a18b4058860d01b205ac13a809e8173009c158809f89ee1992040c0270006020417582e303d6092c04f80ad804e019a04fc223095602c40be860d02d6267c0d5812101321182034c003059201a41c7809f0cae171432881030cb1) (ReplayFast.packedGroup 6 0x24c2ea40a581ca0292044c2290111031e51b80c70359043e3b586db03961e8a086c07b09e5039607284c8807b113c01e4105832e213c21b892082071ac442d40fb84a61fca06bc19d13f1022e010808a81671fdc059884c8117022c42787f9099e23c2045c1070116217a069c44b07e612a2045c10701161f6202cc91d07561fea024c0d301ae0122020c0fb00b2010207dc93510aa0724481405d90aa244413287fa808708a4021400589c2001402e40b7800602da07cc3c7050903de087810d0035013e083876a804b013c012837f0b7503d62ac88f281e71fec49c885504d61fec49c873110aa22e4220812b036503b600b899301c103ae07983d881bf075403040db81be28da005c00b01b503960dc81b10e0d038e12a80b3109103860a189b3146d037e4fa8017045903760f082b281931d3c42a893503961cc2063c04d06e5030e4d98764816f05e41fc400d801a158c061405380a605ac2d480b70035002e00580c701921b7206dc79712220314397400d801a177a018c5b70d6e00c434640d98e62215449a82af1239035e0e081cd0e0d035600e838681770dcc05d87ce81a7215439881c71205034600e80a0818717c4047863e81831cd437d821d0db502f60978734806b1994179818d000600d4425403f800600fa05cc36109ca090c4cb835f0f9102d60a8814b02d50236058808d0d1902be05787d881031fdc4858919010223ba058c0b110961fd413589088167099405940718c5e0ae403840b384ae23ba04bc09707b502c613187d904c22002057c26910bd01660e781c1114900d601a829700b21a02033c06710990106020887a81471fec13589388043008412c409f814602bc04f87a4815f0d7c1a4879c81471e7c4958353126d027e1a5892e813310043204097812e13e43d24097869e0d4c3cc40958b2218ba046c7cd120a12d4484408b81022122042c53d0bc9020e16a8568810300bc198407f8006082203ec003044101e623b87ec80ef0b54148407582e60b62036c0b5094a24ac1a8879e80cb000c2f04061803a01b202cc2a30c11014602887a50b1a1e7a028c051123a0d9449b405186be0d6449140498e82070c43d4041838a25a201ac2970c9500c614c8626804b0fb4024402388061af2010c10100b100760128485006a0094010801d140e0b4430680350062009400180c1109a1cbc48a80770396019200ec02100620074060861300061e3c168884d0e5e01dc21b80230552018445a402180a2010401a8033006218c40104041806a0144018861301ae00cc00e80410006231c0da864303ce18c43294051806a03540188025140e01443064035804a00d42b34041804a00741258596806301d40208031003a134c3a84075803a1992022c7a710be080c46a4041806a035c07680d5003a011201ac07907f60094125842b05f600743798075083a112c03e804104fa00d40b180950a1101f6012801d09e21a0c3068a0480eb092c24184db06da26ec03a40798912009203ac27d09e101ae0018799109e080c4644031890a009601280310919018e22a8501060101860df811c80830ca4031403180620074020802500c20f5c13e807480630104309801d08b600c4012859680c300c400e803308420184031c6f3024209f2030c041003a01d2020c01d0a9a00c41e68041004a0074018860d0b4e1a24085800305d6245a020c01d006215341e6860d0bf2112403180250b4e1a2408580030182010403584a106d20184175890a80d70074018854d079a183401285a702c20f5c2e581630939010600e80310a9a0f3430680250b4e1a24175804080c7009400e80310c1a169c344810b00060bac488404180061bec39a821b0e5d00c6031802501ba01c4317801d0a9a010430681a7034a181c2fc856d00d61bcc223803503ee0ae401880950115018e01280dd0c5e16ac17d84150c1a164404586d714520a941ee80fa808303742a68702807f23ec425821b120d00c61ae8752803307cc00c81f0804f1aec24f86bc804b009c01280790c26122c01880d301b20e1400e807d00060824155804100fe06f41414025891600c4013801d0006030401280830566009403d818901a6036400e8003018200fc269808500c6020404680990242268a040c07b031200745128117034e0694040808c810b01ec0c482e3057a027c090809905d5020e155803f09a60a0a01fc84b120e1cb447f89050e8610f401f407d8006082430382b3024a26e41ef82bb013d01e600187aa804b01ec0c480d301b20e1436a802503ea0024211833480ef213448a872f0396018a03ac28b056201fa018c027003a18cc06d80710c5e00c4211854d05d6094405782e3016206a415c827f0afa0aac14185e28063009c00e86070c5e01c415980310bc60ae44dc828680630b842bf81f2804f035c1c2801d00e218bc01882b90566178c1438027002e09e2018c0d705c601c2013c1630515009603d8a25004a17ea010c0210d5e0b3c351402185ae0b2c352401f87a6181a00ec2d10062007c01081e1004e007406081af00062134032806280cf1fdc135891880cb000c1b7801712160e1404583e500ee11dc0be84830146112c01c8919060e06dc3fb401f80420784013801d031603040d78003091a085c10480d301b2005c03d807900c6007c08c803b083a028c1e684bd033e))) (q (q (ReplayFast.packedGroup 6 0x217c05782010101004e00980298912000c016401382520aca002c2b30252004c2ff801d000a27f44db83eb01a601e4001811c802700441598005002a092c0d682710011004623c85910d860dc2004c5030159001601480130022002415983f3002a1b9402a802b071612242b883f313ba0acc003801d0006000403680050d0e031426b402b856600a400a819f0346092c24480c68053012c0238622801712241598007003a06bc140847d005e0344175810b0006000448589150f2e00ac1ac8029041622d40ea800a805f0dbc22684db0225008e00184890001008601080b1003a298c0508151090a0fcc12782730bfa00cc059400d8216008c03b800d05da18ea016c1230001007e3ae87a7076a1e6200dc14d0292007c4cf8153031600b401c80f7003500b6159801f03ae05340ea85210f020ab200dc01b0559007e00e8149029a00e411280150565006e08a80c2803315dc08840058f3a1b6c3d1879b0f4e043c2198a570ac2132a000c0051272007c227846f10aa006449a80051272007c227801b0ff623cc0738257005a00bc39880c90256102c03484fd09c22674000808f0f3d00be479803b005b00b41cb806110aa006449a801b0ff61cc40648492805b00b4017803b800a24e4184801e805b215401781af003224d40028939003e113c00d87fb0e6204ac25388f30aba0e74016402f835e006449a80051272007c227801b0ff60e5c0178731025621542ae8070805f001449c82ef003d00b61de89308033007c003858b005a006400e84850176007c04c84c30b562444021803b016a01ba016c01f14521cc400d87fb0256215402d88b9009a01ca00fc01b0ff600b4017801f025a01840ed8902803f215401780051272006c02c891d003e1fea017c02d0036016448e87fb10aa00bc4798257023e041a017c01b0082215448e80590ff600bc49a81370a7213fc01680051272125c06f8133081a01744ee84c30b560d9c377402d80361fec48e802f00b21cc4095802d126a0a4c21a885501b20324020853901361694251805d09c6050445c88f300a609c417482b901b500b600d87fb0e6204ac02c891d000a24e442a801f8946017a002c01b0ff621541358441000a247400f802d00921cc4052812b0079012608f802c807b0a740e988f301fa24c2016c005123a006c3fd80f110a9007e002891d10aa006c3fd83ad1206293400d87fb120621541d68005123a09ac14f811f0e6100160028a29126a12d400d87fb10aa09ac346400590aa006c3fd826b0e6204ac0028903009201442fb400580361cc424d80f300361fec42a8005126a04ac01681d7055609b413880f4800b04ac1d680048037006c2eb801e8037006c00fc099098616ac3f289108037247401e8855003629b429884d100ca24d400f8939096a104200fc03d123a2154536852f0aa201d447981391262007c50f407580ea00f442a891d0036019449a8a6d0a62134421b83250dc622e203ac03d10aa247400d806514da14c42688935120612ec2084065835e0184064403d90aa00f448e8091074a0e64499893100ca00f4048891d073224c41d283b9126500f601e8939074e0e6c4998931048a05542d5403d872e00f2039c485126d01c623788f280370074242801a80cb1fc4495893708e204c42a383f109be14bc29d833d00e605543cf405b90aa040403280a280a7014c39840418082016c3fd406590aa095c02fc42d11e5016e481885506422472029ca47124d0146140800703c500a62fa85c30be217542ef85f3093e01d2012c003122d006600385570069001621981cb000900560f0800781d211ac242800300be001c00a831f012e00644fc80948033017c242801d01aa0dec2d54007804a075c0ed805f00061214028848b013e0cb41f58397005218bc0328053012a006409582b500e2001c0848085077a0f0c29982f304ae016a012c05f0006121400e862f0bc6122c04f85ab01de025406b802480a3017c00184850916014202fc3eb08d60464068805f003a1674235848501a2000c007807f00f603dc179806708de020a02fc15702a60f2a00dc93710aa086c2d5809d122100561f5846b00be005424285e303b2014c097801b0c4e12e404280f9016e1872029c0030181006e00a848508d6017c2f1800303b20f241e28085023612e43678627098202f200ac01b003a272c00a89bd003711ac02f84690c0e05240a68039003a003c00d8089017e0494029408981b6022451b401b829a05244cf801d001e00e44fd81ad072603ac00d40b7890a122c05c40b3934a037204cc00313d5020e05980e301f61f62022c003008900360b7800d026a1abc2ef82b7016e157c0ae81468047026435c80990046026431e40778be218fc355808302ba01da006c003001904e61e084ae826f10d418b40cd82ee033209ac0030b09016e41488570ed6214c424805b0df504ce0d780610af902ee50580ba800b09ac002404d887a06ca002c02d032a288400284fc80870134021413186220b1a071c2c901c504a606b82ac824f04e42f74123803a0df2090c44d14cd031606285e6823f06bc0304099813210141ff863e81330264366411d80da03a2081c103096a011208dc0030b461e8410e893c822f000c3cb411385d602b2057c01d0dbd019e0338267015d04461d7808a811b000c04640e58d0e) (ReplayFast.packedGroup 4 0x3fc387877700620014164801b0a5a139c11c809301d10016168800100fe00743bb80310036149c28580070022006404381e5001e01f4218801503ca1ddc018801b0a4a144429684e7000e004404381af000605dc00280a90196005c1134005810e1ddc01880030016029c002810d0cea0ddc338859b05d9002e3bb80070062000c00580cc801f00c4007401b80060be200cc00305a221341688117043a000401240178e46018a00ac5e7090217d2009c00700170ddc005401180062452007c001007d002e000848c801317cc2f883e90bd500060118377000200a42de8606800b02a4055867280030024002804b091200740008143002e002c4d980ed01c2036c09089f703d627f41d483ea800b12140024001800212140ef400b890a0154000801d001e078c4db855b0002034c0464009800200d2002c1e30003004c000800309120044016400180020dbc00082b3000e17fc05980088003122400a83f313ba000c00e800100160114002837b004d002e005801b0042019a00ac68d00160fcc4ee8003056600740d78015003601ac02282dd003d00561f9801d056600640158a630b3a1b942e0801480571a341f989dd00060acc0038102803f039402740198d1a002c1f989dd0566001c0018105028200740d780190116039416e801f11aa)) (q (ReplayFast.packedGroup 2 0x12341bb87770062000c00286cb0b321aea002c001000a001c24683770eee00c400e8003001205dc17f85290a3a002c053815f0462202c0c8826f0d36166434c400b8eee00040028031000605dc17f852d09ce001c2468377019e015c39f400580260012004c5f10baa127c1f1800902f6049c2f64005803a) (ReplayFast.packedGroup 0 0x82b3006a0006018800700020074001848d06ee003401b8001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15603 : (runProg 6 (evenMask 217) (s15603,get4 s15603 0) p15603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h120 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s15603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7094 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u22 Z1081 22),Z2363,(R (R Z4935 u76 76) u124 124)⟩,⟨⟨(R u65 Z237 65),(R Z7237 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1394,(R u22 Z2773 22),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100)⟩,⟨⟨Z459,(R Z7504 u88 88),Z459,Z459⟩,(R u49 (R u1 Z1669 1) 49),Z3498,(R Z6753 u82 82)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7716,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2053 u36 36) u56 56),Z3854,(R Z6916 u82 82)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7170,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1100 22),(R u113 Z2529 113),(R (R (R Z5014 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z7270 u82 82),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1410,Z2981,(R (R Z5648 u112 112) u124 124)⟩,⟨⟨(R u79 Z555 79),(R Z7528 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1762 u100 100),Z3595,Z6783⟩,⟨Z950,Z2145,(R (R Z4330 u36 36) u100 100),(R Z6955 u88 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7194 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1207 u56 56),(R u49 Z2550 49),(R (R (R Z5156 u36 36) u100 100) u126 126)⟩,⟨⟨Z353,Z7395,Z353,Z353⟩,(R (R Z1495 u95 95) u125 125),Z3194,(R (R (R Z5766 u36 36) u100 100) u124 124)⟩,⟨⟨Z671,(R Z7564 u88 88),Z671,Z671⟩,(R Z1920 u102 102),Z3649,Z6822⟩,⟨Z981,Z2172,(R (R Z4749 u76 76) u124 124),Z6990⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z7215 u82 82),(R Z167 u36 36),(R Z167 u36 36)⟩,Z1303,(R (R Z2668 u36 36) u56 56),(R (R Z5267 u96 96) u126 126)⟩,⟨⟨(R Z404 u88 88),Z7436,(R Z404 u88 88),(R Z404 u88 88)⟩,(R (R (R Z1547 u86 86) u90 90) u96 96),Z3357,Z6723⟩,⟨⟨(R u79 Z742 79),Z7636,(R u79 Z742 79),(R u79 Z742 79)⟩,Z1941,Z3761,Z6898⟩,⟨(R (R Z1019 u82 82) u88 88),(R u44 Z2246 44),(R Z4853 u96 96),(R Z7043 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7100,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1085 22),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100)⟩,⟨⟨Z249,(R Z7241 u82 82),Z249,Z249⟩,Z1398,(R u128 (R u120 Z2899 120) 128),(R (R (R Z5544 u36 36) u90 90) u100 100)⟩,⟨⟨Z483,(R Z7511 u88 88),Z483,Z483⟩,(R u113 (R u65 Z1695 65) 113),Z3525,(R Z6760 u82 82)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7728,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2083,Z3873,Z6934⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7174 u82 82) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1167,(R u113 Z2534 113),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126)⟩,⟨⟨(R u15 Z308 15),(R Z7277 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1414,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z5709 u36 36) u96 96) u100 100)⟩,⟨⟨Z579,(R Z7537 u88 88),Z579,Z579⟩,Z1785,Z3616,Z6792⟩,⟨Z966,(R u44 Z2150 44),(R Z4510 u126 126),Z6960⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7202 u82 82) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1274,(R u113 Z2570 113),(R (R Z5224 u90 90) u96 96)⟩,⟨⟨Z372,(R Z7401 u88 88),Z372,Z372⟩,Z1500,(R Z3203 u64 64),(R (R (R Z5777 u36 36) u100 100) u124 124)⟩,⟨⟨Z702,Z7596,Z702,Z702⟩,Z1927,Z3668,Z6832⟩,⟨Z985,Z2182,(R Z4775 u102 102),Z6997⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z7219 u82 82),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1307,(R u120 Z2680 120),(R (R (R Z5276 u36 36) u100 100) u126 126)⟩,⟨⟨(R u1 Z415 1),Z7443,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1551 u86 86) u90 90) u126 126),Z3412,Z6730⟩,⟨⟨(R u79 Z751 79),Z7670,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1977,Z3771,(R Z6902 u82 82)⟩,⟨Z1049,(R u44 Z2254 44),(R (R Z4860 u36 36) u100 100),(R Z7050 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u22 Z1089 22),(R u49 Z2509 49),(R (R Z4987 u76 76) u112 112)⟩,⟨⟨Z262,(R Z7246 u82 82),Z262,Z262⟩,Z1402,(R u49 Z2921 49),(R (R (R Z5598 u36 36) u96 96) u100 100)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7515 u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1712,Z3536,Z6764⟩,⟨⟨Z917,Z7746,Z917,Z917⟩,Z2108,(R Z4070 u76 76),Z6945⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7185 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u49 Z2542 49),(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨⟨(R u79 Z334 79),(R Z7292 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z5723 u96 96) u102 102) u124 124)⟩,⟨⟨(R u15 Z621 15),(R Z7546 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1789 u36 36),Z3633,(R Z6799 u88 88)⟩,⟨Z971,Z2154,(R (R Z4568 u36 36) u100 100),Z6979⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7206 u82 82) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1286 u90 90),Z2594,(R Z5247 u96 96)⟩,⟨⟨Z380,(R Z7408 u88 88),Z380,Z380⟩,(R u22 Z1511 22),Z3320,(R (R Z5803 u102 102) u112 112)⟩,⟨⟨Z711,Z7611,Z711,Z711⟩,Z1931,Z3697,Z6860⟩,⟨Z989,(R Z2188 u108 108),(R Z4783 u126 126),Z7020⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7224 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1369,(R u49 Z2706 49),(R (R (R Z5464 u36 36) u100 100) u102 102)⟩,⟨⟨(R u65 Z440 65),(R Z7491 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u63 (R u15 Z1572 15) 63),Z3420,Z6735⟩,⟨⟨(R u15 Z761 15),Z7695,(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2027 u111 111) u119 119),Z3794,(R Z6906 u82 82)⟩,⟨(R Z1070 u86 86),Z2295,(R (R (R Z4864 u36 36) u100 100) u112 112),Z7080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7131,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u22 Z1093 22),(R u49 Z2524 49),(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨⟨Z284,(R Z7255 u82 82),Z284,Z284⟩,Z1406,(R u113 Z2958 113),(R (R (R Z5608 u36 36) u100 100) u102 102)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z7521 u88 88),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,Z1758,Z3561,(R Z6779 u88 88)⟩,⟨⟨Z940,Z7766,Z940,Z940⟩,(R u44 Z2138 44),(R (R Z4114 u76 76) u124 124),(R Z6949 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7190 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1190,(R u49 Z2546 49),(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u79 Z343 79),(R Z7313 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1478,(R u44 Z3087 44),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112)⟩,⟨⟨(R u79 Z648 79),(R Z7551 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1874,Z3641,Z6810⟩,⟨Z976,Z2168,(R Z4734 u76 76),Z6983⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z7211 u82 82) u88 88),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1297,(R u113 Z2623 113),(R Z5260 u96 96)⟩,⟨⟨Z394,Z7419,Z394,Z394⟩,Z1516,Z3327,(R Z6714 u82 82)⟩,⟨⟨Z718,Z7627,Z718,Z718⟩,Z1937,Z3704,Z6883⟩,⟨Z1006,(R (R Z2237 u108 108) u111 111),(R (R Z4828 u36 36) u100 100),(R (R Z7039 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7228 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1389 u95 95) u123 123),(R u113 Z2733 113),(R (R (R Z5472 u36 36) u100 100) u126 126)⟩,⟨⟨(R u65 Z449 65),(R Z7500 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1628 u64 64),Z3489,(R Z6749 u82 82)⟩,⟨⟨(R u15 Z767 15),Z7703,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2032,Z3830,(R Z6910 u82 82)⟩,⟨(R u22 Z1077 22),(R (R Z2344 u111 111) u125 125),(R Z4924 u76 76),(R Z7085 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7097,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u22 Z1082 22),Z2364,(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z239 65),(R Z7238 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1395,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z5540 u90 90) u96 96) u124 124)⟩,⟨⟨Z475,(R Z7505 u88 88),Z475,Z475⟩,(R u49 (R u1 Z1675 1) 49),Z3500,(R Z6755 u82 82)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R Z2056 u36 36) u56 56),Z3861,Z6921⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7171,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u113 Z2530 113),(R (R (R Z5015 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z7271 u82 82),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z1411,Z2989,(R (R (R Z5653 u36 36) u96 96) u100 100)⟩,⟨⟨(R u79 Z556 79),(R Z7529 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1763 u102 102),Z3613,Z6784⟩,⟨Z951,Z2146,(R Z4426 u96 96),(R Z6956 u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7195 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1259,(R u49 Z2551 49),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨Z365,Z7397,Z365,Z365⟩,(R (R Z1496 u95 95) u125 125),Z3195,(R (R (R Z5770 u36 36) u100 100) u112 112)⟩,⟨⟨Z688,(R Z7565 u88 88),Z688,Z688⟩,(R Z1922 u102 102),Z3651,Z6826⟩,⟨Z982,Z2179,(R (R Z4758 u36 36) u100 100),Z6991⟩⟩,⟨⟨⟨Z173,(R Z7216 u82 82),Z173,Z173⟩,Z1304,(R (R Z2670 u36 36) u56 56),(R (R (R Z5268 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z405 u88 88),Z7437,(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),Z3359,Z6727⟩,⟨⟨(R u79 Z743 79),Z7640,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1942,Z3762,Z6899⟩,⟨(R (R Z1022 u82 82) u88 88),(R u44 Z2248 44),(R (R Z4855 u96 96) u112 112),(R Z7044 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7104,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u22 Z1086 22),(R (R Z2399 u102 102) u126 126),(R (R (R Z4977 u76 76) u90 90) u124 124)⟩,⟨⟨(R u22 Z255 22),(R Z7242 u82 82),(R u22 Z255 22),(R u22 Z255 22)⟩,Z1399,(R u128 (R u120 Z2902 120) 128),(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112)⟩,⟨⟨Z484,(R Z7512 u88 88),Z484,Z484⟩,(R u113 (R u65 Z1701 65) 113),Z3528,(R Z6761 u82 82)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7730,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2104,Z3874,Z6935⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7176 u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1176 u88 88) u95 95),(R u113 Z2536 113),(R (R Z5023 u76 76) u102 102)⟩,⟨⟨(R u15 Z309 15),(R Z7288 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112)⟩,⟨⟨(R u44 Z580 44),(R Z7539 u88 88),(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1786 u36 36),Z3617,(R Z6793 u88 88)⟩,⟨Z967,(R u44 Z2151 44),(R (R Z4546 u96 96) u124 124),Z6970⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7203 u82 82) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1282 u90 90),(R u113 Z2572 113),(R (R (R Z5225 u36 36) u90 90) u100 100)⟩,⟨⟨Z374,(R Z7402 u88 88),Z374,Z374⟩,(R u22 Z1502 22),Z3317,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124)⟩,⟨⟨Z705,Z7601,Z705,Z705⟩,Z1928,Z3690,Z6836⟩,⟨Z986,(R Z2184 u108 108),Z4778,Z6999⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z7220 u82 82),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1308,(R u120 Z2686 120),(R (R Z5283 u102 102) u124 124)⟩,⟨⟨(R u1 Z426 1),Z7472,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z3413,(R Z6731 u82 82)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z7687,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z1978,Z3773,(R (R Z6903 u82 82) u88 88)⟩,⟨Z1063,(R u44 Z2255 44),(R (R Z4861 u36 36) u100 100),(R Z7051 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1090 22),(R u49 Z2514 49),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u22 Z263 22),(R Z7247 u82 82),(R u22 Z263 22),(R u22 Z263 22)⟩,Z1403,(R u49 Z2932 49),(R (R Z5599 u96 96) u102 102)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z7518 u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R Z1734 u36 36),Z3551,(R Z6765 u88 88)⟩,⟨⟨Z927,Z7750,Z927,Z927⟩,Z2110,(R (R Z4078 u76 76) u96 96),(R Z6946 u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7186 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u22 Z1183 22),(R u49 Z2543 49),(R Z5062 u96 96)⟩,⟨⟨(R u79 Z335 79),Z7296,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R u63 Z3025 63),(R (R (R Z5748 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z645 79),(R Z7548 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1813 u100 100),Z3635,(R Z6803 u88 88)⟩,⟨Z973,Z2155,(R (R (R Z4574 u36 36) u100 100) u112 112),Z6980⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7207 u82 82) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,(R u49 Z2597 49),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z383,(R Z7409 u88 88),Z383,Z383⟩,Z1513,Z3323,(R (R Z5805 u102 102) u124 124)⟩,⟨⟨Z714,Z7614,Z714,Z714⟩,Z1934,Z3699,Z6861⟩,⟨Z990,Z2189,(R (R Z4803 u36 36) u100 100),Z7032⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7225 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1370,(R u49 Z2707 49),(R (R Z5465 u36 36) u100 100)⟩,⟨⟨(R u65 Z441 65),(R Z7494 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u63 (R u15 Z1573 15) 63),Z3452,Z6737⟩,⟨⟨(R u15 Z762 15),Z7696,(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2028 u111 111) u119 119),Z3799,(R Z6907 u82 82)⟩,⟨(R Z1071 u86 86),Z2300,(R (R (R Z4866 u36 36) u100 100) u124 124),(R Z7082 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7136,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u22 Z1094 22),(R u113 Z2525 113),(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨⟨(R Z294 u86 86),(R Z7256 u82 82),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1407,Z2965,(R (R (R Z5613 u36 36) u100 100) u112 112)⟩,⟨⟨(R u15 Z518 15),(R Z7523 u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1759 u100 100) u102 102),Z3572,Z6780⟩,⟨⟨Z941,Z7828,Z941,Z941⟩,(R u44 Z2139 44),(R Z4146 u96 96),(R Z6950 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7191 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u22 Z1193 22),(R u49 Z2547 49),(R (R (R Z5138 u36 36) u96 96) u100 100)⟩,⟨⟨(R u79 Z344 79),(R Z7317 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1479,(R u44 Z3091 44),(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124)⟩,⟨⟨(R u79 Z656 79),(R Z7556 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1894,Z3642,Z6812⟩,⟨Z977,Z2169,(R Z4738 u76 76),Z6984⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z7212 u82 82) u88 88),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1298,(R u113 Z2624 113),(R Z5262 u96 96)⟩,⟨⟨(R Z400 u88 88),Z7423,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u22 Z1517 22),Z3328,(R Z6717 u88 88)⟩,⟨⟨Z720,Z7629,Z720,Z720⟩,Z1938,Z3706,(R Z6884 u82 82)⟩,⟨Z1016,(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z4829 u102 102),(R Z7040 u82 82)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7231 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1390 u95 95) u123 123),(R u113 Z2745 113),(R (R Z5510 u90 90) u96 96)⟩,⟨⟨(R u65 Z450 65),(R Z7501 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1629 u64 64),Z3493,(R (R Z6750 u82 82) u88 88)⟩,⟨⟨(R u15 Z768 15),Z7709,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2034,Z3842,(R Z6913 u82 82)⟩,⟨(R u22 Z1078 22),(R (R Z2347 u111 111) u125 125),(R (R Z4926 u76 76) u96 96),(R Z7088 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7098,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u22 Z1083 22),Z2368,(R (R Z4966 u76 76) u90 90)⟩,⟨⟨Z244,(R Z7239 u82 82),Z244,Z244⟩,Z1396,(R u128 (R u120 Z2896 120) 128),(R (R (R Z5541 u90 90) u96 96) u126 126)⟩,⟨⟨Z480,(R Z7509 u88 88),Z480,Z480⟩,(R u49 (R u1 Z1678 1) 49),Z3505,(R Z6756 u82 82)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7721,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u120 Z2066 120),Z3866,Z6929⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7172,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1130,(R u113 Z2531 113),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z7275 u82 82),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,Z1412,Z2990,(R (R (R Z5671 u36 36) u100 100) u126 126)⟩,⟨⟨(R u79 Z557 79),(R Z7530 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1782,Z3614,Z6790⟩,⟨Z960,(R u44 Z2147 44),(R Z4462 u124 124),(R Z6957 u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7199 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1260,(R u113 Z2568 113),Z5214⟩,⟨⟨Z366,(R Z7399 u88 88),Z366,Z366⟩,(R (R Z1497 u95 95) u125 125),(R Z3200 u64 64),(R (R (R Z5772 u36 36) u100 100) u124 124)⟩,⟨⟨Z689,(R Z7566 u88 88),Z689,Z689⟩,Z1923,Z3661,Z6827⟩,⟨Z983,Z2180,(R Z4773 u96 96),Z6993⟩⟩,⟨⟨⟨Z179,(R Z7217 u82 82),Z179,Z179⟩,Z1305,(R (R Z2672 u36 36) u56 56),(R (R (R Z5273 u36 36) u100 100) u112 112)⟩,⟨⟨Z406,Z7441,Z406,Z406⟩,(R (R (R Z1549 u90 90) u96 96) u126 126),Z3395,Z6728⟩,⟨⟨(R u79 Z744 79),Z7641,(R u79 Z744 79),(R u79 Z744 79)⟩,Z1943,Z3763,Z6900⟩,⟨Z1023,(R u44 Z2249 44),(R (R Z4857 u96 96) u124 124),(R Z7045 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u22 Z1087 22),(R u63 (R u15 Z2411 15) 63),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨Z256,(R Z7244 u82 82),Z256,Z256⟩,Z1400,(R u120 (R (R Z2908 u88 88) u119 119) 120),(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124)⟩,⟨⟨Z492,(R Z7513 u88 88),Z492,Z492⟩,(R u113 (R u65 Z1704 65) 113),Z3530,(R Z6762 u82 82)⟩,⟨⟨(R u22 Z875 22),Z7731,(R u22 Z875 22),(R u22 Z875 22)⟩,Z2105,Z3875,Z6939⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7177 u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u113 Z2540 113),(R (R (R Z5025 u76 76) u102 102) u112 112)⟩,⟨⟨(R u79 Z328 79),(R Z7290 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R Z3015 u90 90) u124 124),(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124)⟩,⟨⟨(R u44 Z581 44),(R Z7542 u88 88),(R u44 Z581 44),(R u44 Z581 44)⟩,(R Z1787 u36 36),Z3618,(R Z6794 u88 88)⟩,⟨Z969,(R u44 Z2152 44),(R (R Z4550 u96 96) u126 126),Z6971⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7204 u82 82) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1283 u90 90),(R u113 Z2573 113),(R Z5236 u96 96)⟩,⟨⟨Z377,(R Z7403 u88 88),Z377,Z377⟩,(R u22 Z1508 22),Z3318,(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126)⟩,⟨⟨Z708,Z7604,Z708,Z708⟩,Z1929,Z3691,Z6837⟩,⟨Z987,(R Z2185 u108 108),(R Z4780 u112 112),Z7014⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z7221 u82 82),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1341,(R (R Z2697 u100 100) u124 124),(R (R (R Z5421 u36 36) u90 90) u100 100)⟩,⟨⟨(R u65 Z434 65),Z7488,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3417,Z6733⟩,⟨⟨Z758,Z7690,Z758,Z758⟩,Z2004,Z3774,(R Z6904 u82 82)⟩,⟨Z1064,(R u44 Z2258 44),(R (R Z4862 u36 36) u100 100),(R Z7052 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7126,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u22 Z1091 22),(R u49 Z2515 49),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100)⟩,⟨⟨(R u22 Z267 22),(R Z7249 u82 82),(R u22 Z267 22),(R u22 Z267 22)⟩,Z1404,(R u113 Z2946 113),(R (R Z5604 u96 96) u112 112)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z7519 u88 88),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R Z1735 u36 36),Z3553,Z6772⟩,⟨⟨Z936,Z7752,Z936,Z936⟩,Z2134,(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z6947 u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7188 u82 82) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z1184 22),(R u49 Z2544 49),(R Z5072 u126 126)⟩,⟨⟨(R u79 Z340 79),(R Z7309 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1447,(R u44 Z3085 44),(R (R (R Z5753 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z646 79),(R Z7549 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1814 u100 100),Z3637,(R Z6804 u88 88)⟩,⟨Z974,Z2156,(R (R (R Z4576 u36 36) u100 100) u112 112),Z6981⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7208 u82 82) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1294,(R u49 Z2598 49),(R (R (R Z5258 u36 36) u96 96) u100 100)⟩,⟨⟨Z390,(R Z7410 u88 88),Z390,Z390⟩,(R u22 Z1514 22),Z3324,(R (R (R Z5812 u102 102) u112 112) u124 124)⟩,⟨⟨Z715,Z7619,Z715,Z715⟩,Z1935,Z3701,Z6866⟩,⟨Z1004,(R u44 Z2191 44),(R (R (R Z4816 u36 36) u90 90) u100 100),Z7035⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7226 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1375,(R u49 Z2719 49),(R (R (R Z5469 u36 36) u100 100) u112 112)⟩,⟨⟨(R u65 Z446 65),(R Z7495 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1617,Z3456,Z6746⟩,⟨⟨(R u15 Z764 15),Z7698,(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R Z2029 u111 111) u119 119),Z3800,(R Z6908 u82 82)⟩,⟨(R Z1072 u86 86),Z2326,(R (R (R Z4867 u36 36) u100 100) u126 126),(R Z7083 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7143,Z35,Z35⟩,(R u22 Z1095 22),(R u113 Z2526 113),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102)⟩,⟨⟨(R Z295 u102 102),(R Z7263 u82 82),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1408,Z2977,(R (R (R Z5615 u36 36) u100 100) u124 124)⟩,⟨⟨(R u79 Z550 79),(R Z7524 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1760 u100 100) u102 102),Z3575,Z6781⟩,⟨Z948,(R u44 Z2140 44),(R Z4186 u126 126),(R Z6951 u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7192 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u22 Z1194 22),(R u49 Z2548 49),(R (R (R Z5148 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z346 79),Z7340,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1481,(R u63 Z3127 63),(R (R (R (R Z5760 u36 36) u100 100) u102 102) u126 126)⟩,⟨⟨(R u79 Z658 79),(R Z7562 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1896,Z3644,Z6814⟩,⟨Z978,Z2170,(R (R Z4740 u76 76) u96 96),Z6985⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z7213 u82 82) u88 88),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1300,(R u113 Z2636 113),(R (R Z5264 u96 96) u112 112)⟩,⟨⟨(R Z402 u88 88),Z7434,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u22 Z1518 22),Z3351,Z6720⟩,⟨⟨(R u15 Z732 15),Z7631,(R u15 Z732 15),(R u15 Z732 15)⟩,Z1939,Z3756,(R Z6887 u88 88)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4836 u124 124),(R Z7041 u82 82)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7235 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1392 u95 95) u123 123),Z2753,(R (R Z5519 u90 90) u124 124)⟩,⟨⟨(R u65 Z452 65),(R Z7502 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1630 u64 64),Z3495,(R Z6751 u82 82)⟩,⟨⟨(R u79 Z786 79),Z7710,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2039,Z3847,(R Z6914 u82 82)⟩,⟨(R u22 Z1079 22),Z2351,(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z7091 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7099,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u22 Z1084 22),Z2381,(R (R (R Z4968 u76 76) u90 90) u96 96)⟩,⟨⟨Z247,(R Z7240 u82 82),Z247,Z247⟩,Z1397,(R u120 Z2897 120),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102)⟩,⟨⟨Z481,(R Z7510 u88 88),Z481,Z481⟩,(R u49 (R u1 Z1679 1) 49),Z3506,(R Z6757 u82 82)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7727,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3868,(R Z6932 u88 88)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7173 u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1150,(R u113 Z2533 113),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124)⟩,⟨⟨Z300,(R Z7276 u82 82),Z300,Z300⟩,Z1413,(R (R Z3012 u124 124) u126 126),(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102)⟩,⟨⟨(R Z562 u76 76),(R Z7532 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1784,Z3615,Z6791⟩,⟨Z961,(R u44 Z2148 44),(R Z4470 u96 96),(R Z6958 u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7200 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1273,(R u113 Z2569 113),(R Z5222 u90 90)⟩,⟨⟨Z369,(R Z7400 u88 88),Z369,Z369⟩,(R (R Z1499 u95 95) u125 125),(R Z3201 u64 64),(R (R (R Z5775 u36 36) u100 100) u112 112)⟩,⟨⟨Z695,Z7586,Z695,Z695⟩,Z1925,Z3665,Z6829⟩,⟨Z984,Z2181,(R (R Z4774 u36 36) u100 100),Z6994⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z7218 u82 82),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1306,(R (R Z2673 u36 36) u56 56),(R (R (R Z5275 u36 36) u100 100) u124 124)⟩,⟨⟨(R u1 Z414 1),Z7442,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1550 u86 86) u96 96) u126 126),Z3397,Z6729⟩,⟨⟨(R u79 Z748 79),Z7642,(R u79 Z748 79),(R u79 Z748 79)⟩,Z1944,Z3765,(R Z6901 u82 82)⟩,⟨(R u22 Z1025 22),(R u44 Z2252 44),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z7046 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7116,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z1088 22),(R Z2478 u64 64),(R (R Z4982 u76 76) u102 102)⟩,⟨⟨(R u22 Z261 22),(R Z7245 u82 82),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1401,(R u49 Z2920 49),(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126)⟩,⟨⟨Z503,(R Z7514 u88 88),Z503,Z503⟩,(R u113 (R u65 Z1705 65) 113),Z3531,(R Z6763 u82 82)⟩,⟨⟨Z888,Z7732,Z888,Z888⟩,Z2107,Z3881,Z6944⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7181 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2541,(R (R (R Z5027 u76 76) u102 102) u124 124)⟩,⟨⟨(R u79 Z331 79),(R Z7291 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z3016 u90 90) u126 126),(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126)⟩,⟨⟨(R u44 Z585 44),(R Z7544 u88 88),(R u44 Z585 44),(R u44 Z585 44)⟩,(R Z1788 u36 36),Z3632,(R Z6795 u88 88)⟩,⟨Z970,Z2153,(R (R (R Z4553 u36 36) u100 100) u102 102),Z6972⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7205 u82 82) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1285 u90 90),(R u113 Z2575 113),(R Z5245 u124 124)⟩,⟨⟨Z378,(R Z7404 u88 88),Z378,Z378⟩,(R u22 Z1509 22),Z3319,(R (R (R (R Z5788 u36 36) u100 100) u124 124) u126 126)⟩,⟨⟨Z709,Z7608,Z709,Z709⟩,Z1930,Z3696,Z6854⟩,⟨Z988,(R Z2186 u108 108),(R Z4782 u124 124),Z7018⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z7223 u82 82),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1366,Z2700,(R (R (R Z5454 u36 36) u96 96) u100 100)⟩,⟨⟨(R u65 Z437 65),(R Z7490 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u63 (R u15 Z1569 15) 63),Z3418,(R Z6734 u88 88)⟩,⟨⟨(R u15 Z760 15),Z7694,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2024 u111 111) u119 119),Z3793,(R Z6905 u82 82)⟩,⟨Z1069,(R u44 Z2261 44),(R (R Z4863 u36 36) u100 100),Z7071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7127,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u22 Z1092 22),(R u49 Z2522 49),(R (R (R Z5003 u76 76) u96 96) u102 102)⟩,⟨⟨Z275,(R Z7254 u82 82),Z275,Z275⟩,Z1405,(R u113 Z2947 113),(R (R Z5606 u96 96) u124 124)⟩,⟨⟨(R Z510 u90 90),(R Z7520 u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,(R Z1736 u36 36),Z3560,Z6776⟩,⟨⟨Z937,Z7764,Z937,Z937⟩,Z2136,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z6948 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7189 u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1185 22),(R u49 Z2545 49),(R (R Z5092 u36 36) u100 100)⟩,⟨⟨(R u79 Z341 79),(R Z7311 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1471,Z3086,(R (R (R Z5754 u36 36) u100 100) u102 102)⟩,⟨⟨(R u79 Z647 79),(R Z7550 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1815 u100 100),Z3639,(R Z6805 u88 88)⟩,⟨Z975,Z2167,(R (R (R Z4582 u36 36) u100 100) u124 124),Z6982⟩⟩,⟨⟨⟨Z141,(R (R Z7209 u82 82) u88 88),Z141,Z141⟩,Z1296,(R u49 Z2610 49),(R (R Z5259 u96 96) u102 102)⟩,⟨⟨Z392,Z7412,Z392,Z392⟩,(R u22 Z1515 22),Z3326,Z6713⟩,⟨⟨Z717,Z7622,Z717,Z717⟩,Z1936,Z3703,Z6881⟩,⟨Z1005,(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z4827 u96 96),Z7036⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7227 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1381,(R u113 Z2732 113),(R (R (R Z5471 u36 36) u100 100) u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z7499 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1627,Z3488,(R Z6748 u82 82)⟩,⟨⟨(R u15 Z766 15),Z7702,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2030,Z3823,(R Z6909 u82 82)⟩,⟨(R Z1074 u86 86),Z2339,(R (R Z4923 u76 76) u90 90),(R Z7084 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7150,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1096 22),(R u113 Z2527 113),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z7264 u82 82),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1409,Z2978,(R (R Z5623 u102 102) u124 124)⟩,⟨⟨(R u79 Z551 79),(R Z7527 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1761 u100 100) u102 102),Z3589,Z6782⟩,⟨Z949,Z2144,(R Z4210 u96 96),(R Z6952 u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7193 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u22 Z1196 22),(R u49 Z2549 49),(R (R (R Z5153 u36 36) u100 100) u112 112)⟩,⟨⟨Z349,Z7351,Z349,Z349⟩,(R Z1494 u95 95),(R u63 Z3128 63),(R (R (R Z5764 u36 36) u100 100) u112 112)⟩,⟨⟨(R u79 Z660 79),(R Z7563 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1918 u102 102),Z3647,Z6816⟩,⟨Z980,Z2171,(R (R (R Z4741 u36 36) u76 76) u100 100),Z6989⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z7214 u82 82) u88 88),(R Z166 u36 36),(R Z166 u36 36)⟩,Z1302,Z2656,(R (R Z5266 u96 96) u124 124)⟩,⟨⟨(R Z403 u88 88),Z7435,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u22 Z1520 22),Z3352,Z6722⟩,⟨⟨(R u15 Z735 15),Z7632,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1940,Z3759,Z6890⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z2241 u111 111) u123 123),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z7042 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7236 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1393 u95 95) u123 123),(R u22 Z2762 22),(R (R (R Z5522 u36 36) u90 90) u100 100)⟩,⟨⟨Z455,(R Z7503 u88 88),Z455,Z455⟩,(R Z1631 u64 64),Z3496,(R Z6752 u82 82)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7715,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2045,Z3848,(R Z6915 u82 82)⟩,⟨(R u22 Z1080 22),Z2362,(R (R Z4928 u76 76) u102 102),(R Z7093 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15603 ok15603)
