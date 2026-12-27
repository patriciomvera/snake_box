import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26749 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066832859176) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 103365233573926) (lf 57727649128487) (lf 57727649128487)) (lf 1098995421161226388) (lf 114852675792889672658419772)) (node (node (lf 11476885643) (lf 1835104) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 129755928952906) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 3326217)) (node (node (lf 14161436819) (lf 15570108511) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1098993765584617520) (lf 1564859) (lf 1564859)) (lf 7315742763) (lf 3244363)) (node (node (lf 103914654638221) (lf 7748398199865981878284) (lf 103914654638221) (lf 103914654638221)) (lf 1843407) (lf 16846332147) (lf 95667175669776))) (node (node (node (lf 4630618117) (lf 123156577386536) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 13288128560) (lf 102816082649227) (lf 102816082649227)) (lf 9076798002144061571222) (lf 1153060609204256956)) (node (node (lf 10537279629) (lf 7896071250339426730030) (lf 10537279629) (lf 10537279629)) (node (lf 9076653868811560468630) (lf 891803990382477350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990885) (lf 3440925)) (node (node (lf 450583) (lf 9127198728) (lf 450583) (lf 450583)) (node (lf 1613893) (lf 1099005864776204392) (lf 1613893) (lf 1613893)) (lf 1639378441600868458) (lf 3318163)) (node (node (lf 1319063) (lf 8707709956493916209164) (lf 1319063) (lf 1319063)) (lf 133605092925651) (lf 139104664461525) (lf 7896071233846752313360))) (node (node (node (lf 13355786375) (lf 131953073193006) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 134152364916786) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14564376788) (lf 1958111)) (node (node (lf 7600842263877932630150) (lf 131954281152576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 107764488110128) (lf 138001260109995) (lf 138001260109995)) (lf 15906676933) (lf 3244337)) (node (node (lf 1261056276323008520) (lf 909801896485978120) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 117661570228358) (lf 9002984000946279481426) (lf 117661570228358) (lf 117661570228358)) (lf 16175194343) (lf 3260781)) (node (node (lf 532513) (lf 129752305074196) (lf 532513) (lf 532513)) (lf 48933972369429) (lf 16577650871) (lf 95667980976156))) (node (node (node (lf 92368171745412) (lf 119859250413626) (lf 92368171745412) (lf 92368171745412)) (node (lf 3959873587) (lf 134153036005436) (lf 3959873587) (lf 3959873587)) (lf 68725718605909) (lf 17248952545)) (node (node (lf 9731940489) (lf 138553498501216) (lf 9731940489) (lf 9731940489)) (node (lf 8389140541) (lf 909834881834975280) (lf 8389140541) (lf 8389140541)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 1286173) (lf 7748299120674179547148) (lf 1286173) (lf 1286173)) (lf 1941701) (lf 13577380161132323242088) (lf 3187075)) (node (node (lf 100617059377319) (lf 1098979474081218580) (lf 100617059377319) (lf 100617059377319)) (lf 64327135043605) (lf 16980599003) (lf 113260167282716)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 127554489745446) (lf 128105521160359) (lf 128105521160359)) (lf 103367511432038939215151126) (lf 139105067245805)) (node (node (lf 1155085) (lf 131955220676686) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 134154512400466) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12987084341976450695200) (lf 3326221)) (node (node (lf 172037) (lf 76974940848136) (lf 172037) (lf 172037)) (node (lf 11806492703664705601584) (lf 1098997064119550000) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16846266603) (lf 3490127)) (node (node (lf 846764701413228692) (lf 882782497342357516) (lf 846764701413228692) (lf 846764701413228692)) (lf 15101190289) (lf 16577880243) (lf 1179664))) (node (node (node (lf 13221568645) (lf 8855392010868080934952) (lf 13221568645) (lf 13221568645)) (node (lf 128654538793098) (lf 753712) (lf 128654538793098) (lf 128654538793098)) (lf 5973401685) (lf 1007711)) (node (node (lf 3154255887) (lf 8265105211006091182126) (lf 3154255887) (lf 3154255887)) (node (lf 12416630952) (lf 101166478655530) (lf 12416630952) (lf 12416630952)) (lf 133056612319460) (lf 3490079)) (node (node (lf 14429642899) (lf 107761266884616) (lf 14429642899) (lf 14429642899)) (node (lf 1459221260487139332) (lf 972880879779774524) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16175177963) (lf 3473761)) (node (node (lf 1269903) (lf 972854491500707852) (lf 1269903) (lf 1269903)) (lf 133605361377491) (lf 134706416615636) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 1490998) (lf 13355901063) (lf 13355901063)) (node (lf 26941189333009) (lf 13557497930) (lf 26941189333009) (lf 26941189333009)) (lf 51133398278219) (lf 1056893)) (node (node (lf 26939175837705) (lf 8855446067257749012544) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227824150620029098) (lf 118759604551728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7047274535) (lf 3424565)) (node (node (lf 6107389979) (lf 1062924286098276360) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 1098997064119582808) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 3441009)) (node (node (lf 6510092321) (lf 846758097833033748) (lf 6510092321) (lf 6510092321)) (lf 64327135158341) (lf 13872528069060857757784) (lf 1277980))) (node (node (node (lf 1006739467) (lf 1572928) (lf 1006739467) (lf 1006739467)) (node (lf 133053390700723) (lf 13154091076) (lf 133053390700723) (lf 133053390700723)) (lf 53332555767837) (lf 3162371)) (node (node (lf 1812111379) (lf 9298140914424935563348) (lf 1812111379) (lf 1812111379)) (node (lf 139101174472891) (lf 1044942872669356080) (lf 139101174472891) (lf 139101174472891)) (lf 7584161833) (lf 3547567)) (node (node (lf 51131384569877) (lf 12349177868) (lf 51131384569877) (lf 51131384569877)) (lf 1695823) (lf 16175194349) (lf 3539325)) (node (node (lf 127005875314855) (lf 7969876226739257507860) (lf 127005875314855) (lf 127005875314855)) (lf 119311307530389) (lf 16846250203) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (node (lf 127555698237606) (lf 103365502009386) (lf 127555698237606) (lf 127555698237606)) (lf 135804250415303) (lf 141304224719037)) (node (node (lf 1206980094371930122) (lf 131955623329876) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 101717107859607) (lf 134154915053656) (lf 101717107859607) (lf 101717107859607)) (lf 1153045214564909216) (lf 3490065)) (node (node (lf 117108525670533) (lf 6936606350433440595976) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171361) (lf 1099005860212703280) (lf 106115557171361) (lf 106115557171361)) (lf 16040943787) (lf 3277139)) (node (node (lf 270359) (lf 76971988353036) (lf 270359) (lf 270359)) (lf 1974417) (lf 9224480056519836713138) (lf 119856431841296))) (node (node (node (lf 882786900221427845) (lf 102266258800686) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26941189349415) (lf 12349489202) (lf 26941189349415) (lf 26941189349415)) (lf 6510288981) (lf 2105591)) (node (node (lf 9731956871) (lf 131953610063926) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 945849385739485226) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047258181) (lf 3309863)) (node (node (lf 963870385950048390) (lf 9127559176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369543813) (lf 7969939303522319876164) (lf 15369543813) (lf 15369543813)) (lf 16980517101) (lf 3162467)) (node (node (lf 1564815) (lf 12349243412) (lf 1564815) (lf 1564815)) (lf 981902380739747986) (lf 974963) (lf 8043735258429244735504))) (node (node (node (lf 1140924423) (lf 119858981978166) (lf 1140924423) (lf 1140924423)) (node (lf 62125695688721) (lf 15570763880) (lf 62125695688721) (lf 62125695688721)) (lf 1126021967331868874) (lf 1056865)) (node (node (lf 10035244958226898321416) (lf 123159127523406) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1548349) (lf 134152767569968) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 3506487)) (node (node (lf 12550643867) (lf 846751502910849032) (lf 12550643867) (lf 12550643867)) (lf 15772278987) (lf 8855513644349823500462) (lf 3539313)) (node (node (lf 12953329809) (lf 972858889278455828) (lf 12953329809) (lf 12953329809)) (lf 64327672078421) (lf 1693423836420964440) (lf 123155772080156))) (node (node (node (lf 5033385995) (lf 119859653066816) (lf 5033385995) (lf 5033385995)) (node (lf 4094058517) (lf 118760544075846) (lf 4094058517) (lf 4094058517)) (lf 12839492374438441811996) (lf 3227907)) (node (node (lf 10134659219) (lf 9298167939321234718810) (lf 10134659219) (lf 10134659219)) (node (lf 138551351550138) (lf 972886377069330480) (lf 138551351550138) (lf 138551351550138)) (lf 131957033582820) (lf 3260741)) (node (node (lf 85837127663781805736280084) (lf 118756651761676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 13893198023) (lf 17248952553) (lf 3539327)) (node (node (lf 127005875298439) (lf 945837291782946836) (lf 127005875298439) (lf 127005875298439)) (lf 134704738771141) (lf 2072701) (lf 9298113862040845713436)))) (node (node (node (node (lf 872488965) (lf 113260972589096) (lf 872488965) (lf 872488965)) (node (lf 127555698237576) (lf 11945787440) (lf 127555698237576) (lf 127555698237576)) (lf 118211661586583) (lf 9445872513900345131196)) (node (node (lf 9731940491) (lf 138553095848026) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418967) (lf 129757942218856) (lf 135801968418967) (lf 135801968418967)) (lf 942187) (lf 3490073)) (node (node (lf 954848892909928580) (lf 6936642379230459625480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231151800) (lf 1098986073566904388) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9224444023324234301610) (lf 3424599)) (node (node (lf 188431) (lf 846777894411141132) (lf 188431) (lf 188431)) (lf 12470404365078758055954) (lf 1024117) (lf 7895990169053459496976))) (node (node (node (lf 4765048839) (lf 116559910174766) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 118759201898546) (lf 131403384971407) (lf 131403384971407)) (lf 123709622509781) (lf 2056431)) (node (node (lf 13892706443) (lf 116561118134336) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393267) (lf 909820589391822890) (lf 138001394393267) (lf 138001394393267)) (lf 15906709733) (lf 3309867)) (node (node (lf 1261025489326342152) (lf 765686706665242632) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1468229559387742214) (lf 8560262135479863541828) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7584211023) (lf 3211625)) (node (node (lf 2214830097) (lf 115458653700116) (lf 2214830097) (lf 2214830097)) (lf 1744981) (lf 16577880279) (lf 9298239956233342550032))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446929) (lf 118759872987196) (lf 62126769446929) (lf 62126769446929)) (lf 9224371956382669815962) (lf 8657838145)) (node (node (lf 79724190736521) (lf 131955757547606) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 1044938474622779440) (lf 4094124061) (lf 4094124061)) (lf 16040911015) (lf 3522875)) (node (node (lf 12550627467) (lf 81373255860236) (lf 12550627467) (lf 12550627467)) (lf 1663173) (lf 70926084186217) (lf 3449251)) (node (node (lf 1368103) (lf 846777894948012052) (lf 1368103) (lf 1368103)) (lf 64327403610133) (lf 8389615675) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 1687630) (lf 11476770955) (lf 11476770955)) (node (lf 169328817618964) (lf 134153707094086) (lf 169328817618964) (lf 169328817618964)) (lf 1843423) (lf 3350935)) (node (node (lf 12013723795) (lf 1564720) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 1044946171204288560) (lf 516155) (lf 516155)) (lf 131957033582760) (lf 3211591)) (node (node (lf 103914386186389) (lf 134149814779916) (lf 103914386186389) (lf 103914386186389)) (lf 13893165199) (lf 7852679219) (lf 7822122127965194256400)) (node (node (lf 1035927981128999046) (lf 1062930883168403476) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1098997070630109380) (lf 68727329366109) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 155653) (lf 102265856147496) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 107763280150566) (lf 57727112241161) (lf 57727112241161)) (lf 1098997070629994644) (lf 114852675792889672658288700)) (node (node (lf 13624369291) (lf 1966192) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 134153975529546) (lf 30239992635415) (lf 30239992635415)) (lf 12987084341976450695256) (lf 3178765)) (node (node (lf 1220629) (lf 16375513151) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 118753430536240) (lf 1564855) (lf 1564855)) (lf 8255266891) (lf 3293515)) (node (node (lf 103914386137229) (lf 9002776796880513089548) (lf 103914386137229) (lf 103914386137229)) (lf 1974479) (lf 16443662547) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 13556596784) (lf 129205167055019) (lf 129205167055019)) (lf 9076798002144061472918) (lf 1056887)) (node (node (lf 10537246853) (lf 9298023799943902789678) (lf 10537246853) (lf 10537246853)) (node (lf 106115288719529) (lf 972868784883105830) (lf 106115288719529) (lf 106115288719529)) (lf 1925351) (lf 3522845)) (node (node (lf 712727) (lf 97865662087176) (lf 712727) (lf 712727)) (node (lf 178127595274309) (lf 7969876248729490063420) (lf 178127595274309) (lf 178127595274309)) (lf 1639378441399517284) (lf 3375457)) (node (node (lf 1319055) (lf 9002893890470824935436) (lf 1319055) (lf 1319055)) (lf 118211795902611) (lf 1135041812513980628) (lf 8265006115321614434320))) (node (node (node (lf 11208351879) (lf 138550143057966) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 12617973820) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15034163414) (lf 1958079)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (node (lf 138001260109979) (lf 108863999754288) (lf 138001260109979) (lf 138001260109979)) (lf 16443547845) (lf 3309873)) (node (node (lf 1269787) (lf 972852292208689160) (lf 1269787) (lf 1269787)) (node (lf 126457663250566) (lf 1098993765584699474) (lf 126457663250566) (lf 126457663250566)) (lf 16175194319) (lf 3309933)) (node (node (lf 794657) (lf 134150351650836) (lf 794657) (lf 794657)) (lf 51132995625029) (lf 1112522164304265398) (lf 100066027552796))) (node (node (node (lf 92368641532038) (lf 123157785346106) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816619585683) (lf 111063828348996) (lf 102816619585683) (lf 102816619585683)) (lf 51133398294557) (lf 17248952513)) (node (node (lf 10805715085) (lf 8043735292514105196622) (lf 10805715085) (lf 10805715085)) (node (lf 68723839311901) (lf 945863679390810160) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3473729)) (node (node (lf 51129505521677) (lf 7969660049559096819724) (lf 51129505521677) (lf 51129505521677)) (lf 1613965) (lf 13577380161132323242032) (lf 3219847)) (node (node (lf 96218610196615) (lf 7969840197942238478356) (lf 96218610196615) (lf 96218610196615)) (lf 102762974726248130400632852) (lf 16980598971) (lf 117658213859356)))) (node (node (node (node (lf 1138821) (lf 117659019165736) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 129753513033766) (lf 128104447402121) (lf 128104447402121)) (lf 119311441748167) (lf 139105067245757)) (node (node (lf 15944059559947) (lf 138552290541646) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 14496268376) (lf 101717107957927) (lf 101717107957927)) (lf 12987084341976450662432) (lf 3375377)) (node (node (lf 696341) (lf 6124949611188743929864) (lf 696341) (lf 696341)) (node (lf 11806492703664705601568) (lf 127550328897584) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15906726091) (lf 3539279)) (node (node (lf 846764701413228684) (lf 891789696731316236) (lf 846764701413228684) (lf 846764701413228684)) (lf 16174932113) (lf 16846315731) (lf 113259361976336))) (node (node (node (lf 10000375941) (lf 9298113868637915480104) (lf 10000375941) (lf 10000375941)) (node (lf 128655344099466) (lf 15570108464) (lf 128655344099466) (lf 128655344099466)) (lf 6510288983) (lf 974959)) (node (node (lf 5301739535) (lf 8855401021365870575662) (lf 5301739535) (lf 5301739535)) (node (lf 12886417576) (lf 846770192460939306) (lf 12886417576) (lf 12886417576)) (lf 1876069) (lf 3522847)) (node (node (lf 12282159239) (lf 111059801817096) (lf 12282159239) (lf 12282159239)) (node (lf 1459221260487139332) (lf 9002983988851651575868) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16980484331) (lf 3490145)) (node (node (lf 1564827) (lf 1062926485121892364) (lf 1564827) (lf 1564827)) (lf 133605092909203) (lf 1135041812513980628) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 14094368850) (lf 62125695688745) (lf 62125695688745)) (lf 138003407855819) (lf 8658067553)) (node (node (lf 26940249612297) (lf 9298239982621621616704) (lf 26940249612297) (lf 26940249612297)) (node (lf 9224227824150620029082) (lf 12348784688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7986798631) (lf 3359031)) (node (node (lf 85232590957988797898440714) (lf 1098953083654111240) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1486246156383641610) (lf 9003056061838852423768) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16040911055) (lf 3457393)) (node (node (lf 10805813393) (lf 882786895388868628) (lf 10805813393) (lf 10805813393)) (lf 46734814781461) (lf 1693423836555280472) (lf 113260167282716))) (node (node (node (lf 1812045835) (lf 113262583201856) (lf 1812045835) (lf 1812045835)) (node (lf 133053122240658) (lf 127556503011396) (lf 133053122240658) (lf 133053122240658)) (lf 68725987057693) (lf 3187075)) (node (node (lf 3422724115) (lf 9298167936022699835476) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021021) (lf 1062957271447273520) (lf 139100906021021) (lf 139100906021021)) (lf 13282160193960349040680) (lf 3178821)) (node (node (lf 51131384569869) (lf 103363488743436) (lf 51131384569869) (lf 51131384569869)) (lf 12322920488879339946054) (lf 16175194345) (lf 3359103)) (node (node (lf 127004935774343) (lf 882786896999645204) (lf 127004935774343) (lf 127004935774343)) (lf 134704470319301) (lf 16846250171) (lf 8043735265026314502172)))) (node (node (node (node (lf 1204363) (lf 138549740404776) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 11409260586) (lf 127554691580040) (lf 127554691580040)) (lf 119311441649815) (lf 141304224653501)) (node (node (lf 1206980094170578948) (lf 138552693194836) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135802102669479) (lf 15570108508) (lf 135802102669479) (lf 135802102669479)) (lf 876645) (lf 3375385)) (node (node (lf 85771907383428) (lf 7748263089678137262088) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197728441) (lf 1099008059235991600) (lf 141300197728441) (lf 141300197728441)) (lf 16846250187) (lf 3342675)) (node (node (lf 270351) (lf 1044912086343614476) (lf 270351) (lf 270351)) (lf 131956429406352) (lf 2007157) (lf 123154966773776))) (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 103366038880306) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510288981) (lf 2105583)) (node (node (lf 11745239183) (lf 105565599039546) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550600218) (lf 972870983906361386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852630117) (lf 3326247)) (node (node (lf 5972877333) (lf 127552476479496) (lf 5972877333) (lf 5972877333)) (node (lf 125358554259588) (lf 945863680062013508) (lf 125358554259588) (lf 125358554259588)) (lf 16980484325) (lf 3228003)) (node (node (lf 8191210140627507527822) (lf 103364025614356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1089988771796639890) (lf 974935) (lf 9298113855443775946768))) (node (node (node (lf 1140924421) (lf 123157516910646) (lf 1140924421) (lf 1140924421)) (node (lf 35737416572945) (lf 15839199340) (lf 35737416572945) (lf 35737416572945)) (lf 999919527894007962) (lf 1056833)) (node (node (lf 10035244966473436872716) (lf 123159530176596) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4362575931) (lf 882808885621522480) (lf 4362575931) (lf 4362575931)) (lf 15638257863) (lf 3522871)) (node (node (lf 14698127515) (lf 9002893888271801679880) (lf 14698127515) (lf 14698127515)) (lf 13893197963) (lf 1974385) (lf 3252619)) (node (node (lf 15100813457) (lf 81370034864148) (lf 15100813457) (lf 15100813457)) (lf 51133264076821) (lf 2056315) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 123158187999296) (lf 5033517067) (lf 5033517067)) (node (lf 7852236851) (lf 13288308806) (lf 7852236851) (lf 7852236851)) (lf 794719) (lf 3285391)) (node (node (lf 10403094675) (lf 9298239996915272777818) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 108857825738800) (lf 138551150198940) (lf 138551150198940)) (lf 1080992019110461608) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 9395994636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16040714443) (lf 1153054011731837160) (lf 85771570872336)) (node (node (lf 819750800968704134) (lf 9002956945263654748180) (lf 819750800968704134) (lf 819750800968704134)) (lf 119311307415701) (lf 68727732019293) (lf 8265123215508996046876)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1507376) (lf 1400875) (lf 1400875)) (lf 135804116164759) (lf 1153060609606975676)) (node (node (lf 10537246859) (lf 131956428636256) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925158) (lf 134155988795496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1594336947366314084) (lf 3244315)) (node (node (lf 116558702747780) (lf 7748299118475156291592) (lf 116558702747780) (lf 116558702747780)) (node (lf 9445602264933595545760) (lf 127555697705052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1941613) (lf 3178845)) (node (node (lf 516119) (lf 972878683977744396) (lf 516119) (lf 516119)) (lf 12470512451469814947858) (lf 958549) (lf 9297942718657935556624))) (node (node (node (lf 9597689991) (lf 117659421818926) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 11946131506) (lf 131403384938639) (lf 131403384938639)) (lf 123159866687700) (lf 2056383)) (node (node (lf 11745222791) (lf 117660629778496) (lf 11745222791) (lf 11745222791)) (node (lf 103916399583387) (lf 9002956957358282653738) (lf 103916399583387) (lf 103916399583387)) (lf 16443580645) (lf 3359023)) (node (node (lf 1261056276323024916) (lf 7748398197666958622728) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 127008023109831) (lf 9002983993249698086980) (lf 127008023109831) (lf 127008023109831)) (lf 7584210991) (lf 3309929)) (node (node (lf 4362346525) (lf 118757188632596) (lf 4362346525) (lf 4362346525)) (lf 51133264076883) (lf 16577880247) (lf 92369446043676))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (node (lf 11215908654132681310224) (lf 12617220156) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 53332555817045) (lf 17249050865)) (node (node (lf 9731956877) (lf 123159932829786) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 1062952873400696880) (lf 8389107771) (lf 8389107771)) (lf 16577781959) (lf 3350935)) (node (node (lf 14698111115) (lf 666609713886167052) (lf 14698111115) (lf 14698111115)) (lf 1941707) (lf 62129722695729) (lf 3473785)) (node (node (lf 10846928735012546469894) (lf 882806691967041556) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 64327672045637) (lf 8255135803) (lf 105563585773596))) (node (node (node (lf 13624254603) (lf 1736788) (lf 13624254603) (lf 13624254603)) (node (lf 169332575797298) (lf 118760812511306) (lf 169332575797298) (lf 169332575797298)) (lf 1827035) (lf 3178761)) (node (node (lf 14161207443) (lf 1564856) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 1098989367538040880) (lf 516151) (lf 516151)) (lf 131957033566376) (lf 3293511)) (node (node (lf 103914386186381) (lf 747674507178983436) (lf 103914386186381) (lf 103914386186381)) (lf 16040714383) (lf 7986896947) (lf 92368640737296)) (node (node (lf 1035927981531652230) (lf 1098959680724238356) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 972894631594852500) (lf 68727329366077) (lf 9298167905236374257692))))) (node (node (node (node (node (lf 155659) (lf 105564391079976) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 118758396592166) (lf 57727649128457) (lf 57727649128457)) (lf 1761367) (lf 114852675792889672121417788)) (node (node (lf 13624500363) (lf 2064508) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258023) (lf 14093615186) (lf 65424633258023) (lf 65424633258023)) (lf 12986944728738600517664) (lf 3244301)) (node (node (lf 237589) (lf 1098976173398679602) (lf 237589) (lf 237589)) (node (lf 1564847) (lf 1044953867785797680) (lf 1564847) (lf 1564847)) (lf 7181262891) (lf 3359055)) (node (node (lf 6936696433977169445004) (lf 101164465389580) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1695889) (lf 16443662515) (lf 102264245534736))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (node (lf 102266259726474) (lf 14093533232) (lf 102266259726474) (lf 102266259726474)) (lf 9076798001593970114710) (lf 1056863)) (node (node (lf 702640716170477700) (lf 123156980039726) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105565532897448) (lf 909818390368567334) (lf 105565532897448) (lf 105565532897448)) (lf 1990887) (lf 3359007)) (node (node (lf 5838921751) (lf 12349145096) (lf 5838921751) (lf 5838921751)) (node (lf 178126521409540) (lf 882808887232200764) (lf 178126521409540) (lf 178126521409540)) (lf 1639378441600868452) (lf 3408225)) (node (node (lf 1564833) (lf 909804096717406220) (lf 1564833) (lf 1564833)) (lf 133605361361107) (lf 138554908754148) (lf 9298023783451228373008))) (node (node (node (lf 13355835527) (lf 102266795671606) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 13154844740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 15034163412) (lf 9445859000902036996286)) (node (node (lf 26939175854093) (lf 8043735284817523802176) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001260044443) (lf 111063023042608) (lf 138001260044443) (lf 138001260044443)) (lf 1099008067021611204) (lf 3375413)) (node (node (lf 3959660571) (lf 74772965097480) (lf 3959660571) (lf 3959660571)) (node (lf 126458200121478) (lf 1044953867785830488) (lf 126458200121478) (lf 126458200121478)) (lf 16175194287) (lf 3342701)) (node (node (lf 4362346513) (lf 765693303735009300) (lf 4362346513) (lf 4362346513)) (lf 64327672045651) (lf 7986815065) (lf 102265050841116))) (node (node (node (lf 92368641532036) (lf 131953878499386) (lf 92368641532036) (lf 92368641532036)) (node (lf 133603213631667) (lf 115461874925636) (lf 133603213631667) (lf 133603213631667)) (lf 68725718605853) (lf 17248821441)) (node (node (lf 10805715081) (lf 8265123246295321624660) (lf 10805715081) (lf 10805715081)) (node (lf 8389107741) (lf 972885277557686320) (lf 8389107741) (lf 8389107741)) (lf 7584161895) (lf 3506497)) (node (node (lf 33537050976269) (lf 8707529812508821061644) (lf 33537050976269) (lf 33537050976269)) (lf 1941645) (lf 13577380161132323209264) (lf 3391869)) (node (node (lf 127005338443943) (lf 8707709960891962720276) (lf 127005338443943) (lf 127005338443943)) (lf 119311307530437) (lf 16846315739) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 119858042454056) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 134151559610406) (lf 128105521160329) (lf 128105521160329)) (lf 135804250415315) (lf 139105067180221)) (node (node (lf 9887580933094851559428) (lf 119860995244116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957911) (lf 127557845188696) (lf 101717107957911) (lf 101717107957911)) (lf 17248821465) (lf 3440913)) (node (node (lf 5704491029) (lf 6272523563778688778248) (lf 5704491029) (lf 5704491029)) (node (lf 96718788228421268288176160) (lf 129749620588592) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15906726059) (lf 3162451)) (node (node (lf 846763051944411276) (lf 945832893065068556) (lf 846763051944411276) (lf 846763051944411276)) (lf 1974497) (lf 16846315699) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 8855446054063609479208) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422538) (lf 15838576688) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 6510288983) (lf 115457138689183988937637950)) (node (node (lf 5301985295) (lf 9298239972726016966702) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 882798990016774186) (lf 1531963) (lf 1531963)) (lf 7315726437) (lf 3162407)) (node (node (lf 14429642887) (lf 115457848393736) (lf 14429642887) (lf 14429642887)) (node (lf 15369674949) (lf 1062952873400959036) (lf 15369674949) (lf 15369674949)) (lf 139104396091621) (lf 3514795)) (node (node (lf 1826971) (lf 9932505108) (lf 1826971) (lf 1826971)) (lf 133605361344659) (lf 138554908639444) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 116560447045686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622097) (lf 14497022040) (lf 35737416622097) (lf 35737416622097)) (lf 138003407855771) (lf 8658067521)) (node (node (lf 82208726765350394861289480) (lf 116562057658446) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9224227824150619963546) (lf 127555697705008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6912794663) (lf 3408183)) (node (node (lf 10537361555) (lf 972878683709308936) (lf 10537361555) (lf 10537361555)) (lf 1486246157188947978) (lf 16040911023) (lf 3482023)) (node (node (lf 12953329821) (lf 909808493555744788) (lf 12953329821) (lf 12953329821)) (lf 64327135158293) (lf 1693418338862825560) (lf 116558702215196))) (node (node (node (lf 2885787659) (lf 116561118134336) (lf 2885787659) (lf 2885787659)) (node (lf 133053390676114) (lf 129755526299716) (lf 133053390676114) (lf 133053390676114)) (lf 68725718556701) (lf 3195139)) (node (node (lf 5570207763) (lf 8855446079352376918102) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472861) (lf 1098986069003108400) (lf 139101174472861) (lf 139101174472861)) (lf 132506789404841) (lf 3195205)) (node (node (lf 85835946946058649289785356) (lf 107761535320076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12322920488879339945998) (lf 16175177961) (lf 3383707)) (node (node (lf 100617059360903) (lf 9002893894868871446548) (lf 100617059360903) (lf 100617059360903)) (lf 117112149942421) (lf 16846119099) (lf 8265096193911231774748)))) (node (node (node (node (lf 80273610948740) (lf 105564391079976) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044936279962468488) (lf 127554758180906) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 135804250415255) (lf 139104664527037)) (node (node (lf 1206980094371930116) (lf 131955757547606) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 100617327796375) (lf 15838576732) (lf 100617327796375) (lf 100617327796375)) (lf 942181) (lf 3408153)) (node (node (lf 116558702747794) (lf 630578720796672008) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197728417) (lf 103366441795644) (lf 141300197728417) (lf 141300197728417)) (lf 16846250155) (lf 3424597)) (node (node (lf 516129) (lf 1062926485121531916) (lf 516129) (lf 516129)) (lf 1728595) (lf 8389566579) (lf 131951059927056))) (node (node (node (lf 2617319431) (lf 1425454) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 107764085456946) (lf 96218744414351) (lf 96218744414351)) (lf 729173) (lf 2105535)) (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (node (lf 103916399648939) (lf 93464662769706) (lf 103916399648939) (lf 103916399648939)) (lf 7315693637) (lf 3162411)) (node (node (lf 5972860937) (lf 129751499767816) (lf 5972860937) (lf 5972860937)) (node (lf 1630279) (lf 9002956971651933814852) (lf 1630279) (lf 1630279)) (lf 1135039063399416036) (lf 3260771)) (node (node (lf 1318945) (lf 107762072190996) (lf 1318945) (lf 1318945)) (lf 1089990970819895442) (lf 974903) (lf 8265105194513416765456))) (node (node (node (lf 2751602697) (lf 131953610063926) (lf 2751602697) (lf 2751602697)) (node (lf 62126769446953) (lf 16376070260) (lf 62126769446953) (lf 62126769446953)) (lf 1126021967331868826) (lf 8657969249)) (node (node (lf 10035244966473436872712) (lf 131955623329876) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 35738222026781) (lf 972880879511109680) (lf 35738222026781) (lf 35738222026781)) (lf 15638257831) (lf 3359035)) (node (node (lf 12550627475) (lf 9002956938666584981512) (lf 12550627475) (lf 12550627475)) (lf 14698504331) (lf 62129856946281) (lf 3375481)) (node (node (lf 15101075617) (lf 1062930883168043028) (lf 15101075617) (lf 15101075617)) (lf 64327403610181) (lf 8389615731) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 131954281152576) (lf 9597722763) (lf 9597722763)) (node (lf 7852154901) (lf 127556637229126) (lf 7852154901) (lf 7852154901)) (lf 778327) (lf 3293443)) (node (node (lf 12013707411) (lf 9298240000213807661152) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550108) (lf 972888576092618800) (lf 138551351550108) (lf 138551351550108)) (lf 1080992019110461608) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 127552744914956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 13893197967) (lf 8255348851) (lf 7084252365015470014480)) (node (node (lf 1035927981531660455) (lf 972858889547218964) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 134704738771093) (lf 70926889558077) (lf 8855419025868775440412)))) (node (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966160039946) (lf 12616958000) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 9076798002144061571270) (lf 1153060609606910140)) (node (node (lf 86321394720901) (lf 138553498501216) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925142) (lf 134156257230956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 3375389)) (node (node (lf 1237015) (lf 666607517815701512) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151776) (lf 129754720993372) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 68727060930667) (lf 3244381)) (node (node (lf 86441664369572614215221262) (lf 101164465750028) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 12470512453668838203410) (lf 8389566549) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 119858445107246) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 127555295051826) (lf 855780147877691534) (lf 855780147877691534)) (lf 123159866687700) (lf 2023663)) (node (node (lf 13892706439) (lf 119859653066816) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 101167015542832) (lf 138001394393259) (lf 138001394393259)) (lf 15638241477) (lf 3178801)) (node (node (lf 1261056275651919880) (lf 101164196954120) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 118211393151111) (lf 1098986069003305028) (lf 118211393151111) (lf 118211393151111)) (lf 7449731119) (lf 3178861)) (node (node (lf 6509830173) (lf 9932865556) (lf 6509830173) (lf 6509830173)) (lf 48933972369477) (lf 16577781975) (lf 92369446043676))) (node (node (node (lf 79174032212100) (lf 113262180548666) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124826914795094032) (lf 127555966140476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 68725987057755) (lf 17249050849)) (node (node (lf 9731956873) (lf 138553095848026) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860061) (lf 1098981670956531760) (lf 68723570860061) (lf 68723570860061)) (lf 16577781927) (lf 3375425)) (node (node (lf 14698373275) (lf 828743704692031500) (lf 14698373275) (lf 14698373275)) (lf 1663117) (lf 70926084186161) (lf 3506553)) (node (node (lf 10847144907794660253702) (lf 972878684514615316) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 51132995510293) (lf 16980599027) (lf 7822284264148849655836))) (node (node (node (lf 11476787339) (lf 1753174) (lf 11476787339) (lf 11476787339)) (node (lf 1387172460931465236) (lf 13556744266) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 1827031) (lf 3211529)) (node (node (lf 12013756563) (lf 14967046232) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 972892974139195440) (lf 516143) (lf 516143)) (lf 1925227) (lf 3162443)) (node (node (lf 88521223348365) (lf 7748380185467472363532) (lf 88521223348365) (lf 88521223348365)) (lf 131405532717255) (lf 7718199347) (lf 92368640737296)) (node (node (lf 1384489) (lf 11140464678) (lf 1384489) (lf 1384489)) (lf 1098997070630109332) (lf 68727329235005) (lf 9298239962830412316700))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1376296) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101716168335497) (lf 11140825126) (lf 101716168335497) (lf 101716168335497)) (lf 48934106587207) (lf 114852675792886373586534460)) (node (node (lf 7453250302387237781643) (lf 123159127523406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 129756465823826) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 106390194929471084095537184) (lf 3293453)) (node (node (lf 5704491029) (lf 5460866824533992112136) (lf 5704491029) (lf 5704491029)) (node (lf 1581121) (lf 1062968266563715120) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 3457359)) (node (node (lf 720662262378037388) (lf 846753699786522636) (lf 720662262378037388) (lf 720662262378037388)) (lf 16175079631) (lf 16577880275) (lf 105562780467216))) (node (node (node (lf 10000343173) (lf 7822347321140702724136) (lf 10000343173) (lf 10000343173)) (node (lf 128655344124075) (lf 14496235568) (lf 128655344124075) (lf 128655344124075)) (lf 1777753) (lf 1007735)) (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (node (lf 12886417590) (lf 9002956955159259398182) (lf 12886417590) (lf 12886417590)) (lf 1990891) (lf 3440927)) (node (node (lf 12282159251) (lf 103363220307976) (lf 12282159251) (lf 12282159251)) (node (lf 178127595151364) (lf 9002893916859104002108) (lf 178127595151364) (lf 178127595151364)) (lf 139104396091627) (lf 3440993)) (node (node (lf 1269911) (lf 9002956940865608237068) (lf 1269911) (lf 1269911)) (lf 120410819158163) (lf 138554908754132) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622121) (lf 13289062470) (lf 35737416622121) (lf 35737416622121)) (lf 1794139) (lf 2105473)) (node (node (lf 26939175854089) (lf 8855401031261475225664) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010609527555859234970) (lf 115461069619248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7047274567) (lf 3391797)) (node (node (lf 6107144219) (lf 1044909887320358920) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 1062968266563747928) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040943823) (lf 3285391)) (node (node (lf 6509830161) (lf 101165002260500) (lf 6509830161) (lf 6509830161)) (lf 51132995624981) (lf 7852597337) (lf 105563585773596))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (node (lf 102266796662930) (lf 118760409858116) (lf 102266796662930) (lf 102266796662930)) (lf 68725987057749) (lf 1157563658807279808)) (node (node (lf 720655664502898824) (lf 8855419056655101018196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115557187741) (lf 107758314094640) (lf 106115557187741) (lf 106115557187741)) (lf 7584161893) (lf 3522881)) (node (node (lf 51129237020685) (lf 9395634188) (lf 51129237020685) (lf 51129237020685)) (lf 129755929673868) (lf 132507192107241) (lf 3416479)) (node (node (lf 100616656707719) (lf 7748515297854340235284) (lf 100616656707719) (lf 100616656707719)) (lf 134704738771155) (lf 16846315707) (lf 131951865233436)))) (node (node (node (node (lf 1138823) (lf 123156577386536) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 11408900138) (lf 101166412513416) (lf 101166412513416)) (lf 119311441748119) (lf 141304224719085)) (node (node (lf 1206973497100812292) (lf 123159530176596) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669491) (lf 129756868477016) (lf 135802102669491) (lf 135802102669491)) (lf 15101272225) (lf 3457297)) (node (node (lf 117108525670547) (lf 630578717843881992) (lf 117108525670547) (lf 117108525670547)) (node (lf 11806492703664705503264) (lf 134148203970608) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 16040943819) (lf 3227987)) (node (node (lf 846764701413179532) (lf 972854491231944716) (lf 846764701413179532) (lf 846764701413179532)) (lf 1843345) (lf 16309182643) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 100067235512366) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 16375513136) (lf 1433647) (lf 1433647)) (lf 729175) (lf 2105595)) (node (node (lf 9731956875) (lf 123157516910646) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 891806189405732906) (lf 33539064487979) (lf 33539064487979)) (lf 7852597349) (lf 3227943)) (node (node (lf 14429905047) (lf 118756383326216) (lf 14429905047) (lf 14429905047)) (node (lf 14295801989) (lf 1098981670956793916) (lf 14295801989) (lf 14295801989)) (lf 16175177957) (lf 3539297)) (node (node (lf 1237135) (lf 97866467393556) (lf 1237135) (lf 1237135)) (lf 1089990970954121427) (lf 2023543) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 1507420) (lf 62126769446959) (lf 62126769446959)) (lf 138003407790235) (lf 1056881)) (node (node (lf 10035172900632860393480) (lf 117661569302606) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9224227823600260169882) (lf 129754720993328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040927463) (lf 3424567)) (node (node (lf 10537361547) (lf 7969840191345168711688) (lf 10537361547) (lf 10537361547)) (lf 14698537163) (lf 16040714415) (lf 3506545)) (node (node (lf 15100813469) (lf 945837291111579668) (lf 15100813469) (lf 15100813469)) (lf 51133264076869) (lf 1693423836555182168) (lf 119857237147676))) (node (node (node (lf 5033271307) (lf 117660629778496) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620322962) (lf 134153572876356) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 12839492374438441861148) (lf 3219847)) (node (node (lf 5570453523) (lf 8855446081551400173658) (lf 5570453523) (lf 5570453523)) (node (lf 105565801365660) (lf 909835981346619440) (lf 105565801365660) (lf 105565801365660)) (lf 132506789388457) (lf 3227973)) (node (node (lf 85837127537679366701088780) (lf 115458116829196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12322920488879339913230) (lf 17248952557) (lf 3506559)) (node (node (lf 127005875364007) (lf 7969939277134040809492) (lf 127005875364007) (lf 127005875364007)) (lf 134704470319253) (lf 9298289549712696230074) (lf 8855392004271011168284)))) (node (node (node (node (lf 1089541) (lf 7822284270745919422504) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 129753781469226) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 135804116164807) (lf 1153060609606975724)) (node (node (lf 86321394720907) (lf 123159932829786) (lf 86321394720907) (lf 86321394720907)) (node (lf 135801968418983) (lf 16375513180) (lf 135801968418983) (lf 135801968418983)) (lf 876647) (lf 3424537)) (node (node (lf 116558232961156) (lf 81372987424776) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118368) (lf 107764488306756) (lf 869299194305118368) (lf 869299194305118368)) (lf 15772246187) (lf 3359063)) (node (node (lf 221207) (lf 1098955282677366796) (lf 221207) (lf 221207)) (lf 12470512453668972429395) (lf 8389566549) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 113261375242286) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 108863597101106) (lf 131403384971431) (lf 131403384971431)) (lf 794713) (lf 2056439)) (node (node (lf 11745222795) (lf 113262583201856) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648923) (lf 1044928579018031146) (lf 103916399648923) (lf 103916399648923)) (lf 7852564549) (lf 3195179)) (node (node (lf 5972959241) (lf 134149546344456) (lf 5972959241) (lf 5972959241)) (node (lf 1468229558850871302) (lf 972885277826285636) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1957999) (lf 3342691)) (node (node (lf 270365) (lf 108861583835156) (lf 270365) (lf 270365)) (lf 1089990970954113170) (lf 7986667575) (lf 8855401004873196158992))) (node (node (node (lf 9740061023700435124228) (lf 138550679928886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695639569) (lf 107764756545596) (lf 62125695639569) (lf 62125695639569)) (lf 1126021967331803290) (lf 8657969217)) (node (node (lf 10035244966473436856328) (lf 123159664394326) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 68723839311931) (lf 103360267518000) (lf 68723839311931) (lf 68723839311931)) (lf 16040911047) (lf 3391803)) (node (node (lf 14698111123) (lf 8560262102494514708488) (lf 14698111123) (lf 14698111123)) (lf 1053962173398212746) (lf 62129856946225) (lf 3424633)) (node (node (lf 1008911880453062800) (lf 1098959680723877908) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 48933972254741) (lf 8389615707) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (node (lf 7852236821) (lf 129755660517446) (lf 7852236821) (lf 7852236821)) (lf 778319) (lf 3318163)) (node (node (lf 14161191059) (lf 516144) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 111056849027120) (lf 532543) (lf 532543)) (lf 128108541542568) (lf 3162439)) (node (node (lf 86322065875085) (lf 129751768203276) (lf 86322065875085) (lf 86322065875085)) (lf 16040714439) (lf 7852679251) (lf 85771570872336)) (node (node (lf 1035923583082487942) (lf 8560262109091584475156) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 134704470204565) (lf 70926889492573) (lf 9298140883638609985564)))) (node (node (node (node (lf 1409392645) (lf 119858042454056) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966965346314) (lf 13153894448) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 8191327264458147414166) (lf 1139548161054703804)) (node (node (lf 9731940485) (lf 138554572243056) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651826838) (lf 882796790993518630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925349) (lf 3391773)) (node (node (lf 188435) (lf 91268592222216) (lf 188435) (lf 188435)) (node (lf 1153027620231119008) (lf 134152767570012) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1639371844329750628) (lf 3277149)) (node (node (lf 1319067) (lf 7969840193544191967244) (lf 1319067) (lf 1319067)) (lf 120410953392339) (lf 139104664576213) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 123156980039726) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 129754318340146) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 123159866687700) (lf 2023615)) (node (node (lf 13892968591) (lf 123158187999296) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 103366441533488) (lf 102816351084699) (lf 102816351084699)) (lf 16443613413) (lf 3211569)) (node (node (lf 1261056276323024904) (lf 882780298319101960) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 126458200178887) (lf 972892974407680082) (lf 126458200178887) (lf 126458200178887)) (lf 16175194347) (lf 3244397)) (node (node (lf 270353) (lf 127553281785876) (lf 270353) (lf 270353)) (lf 64327403610195) (lf 16577781943) (lf 7822176177757792567324))) (node (node (node (lf 756683911430455428) (lf 116560715481146) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 129754989428796) (lf 1466419) (lf 1466419)) (lf 53332555816989) (lf 17249050817)) (node (node (lf 88520417976457) (lf 131956428636256) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362575901) (lf 891820483057057840) (lf 4362575901) (lf 4362575901)) (lf 15503777959) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 7453151215494289850380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15906463885) (lf 70926084153393) (lf 3539321)) (node (node (lf 10847144912192706764806) (lf 101165002620948) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 64327672045589) (lf 16980599019) (lf 8265006121918684200988))) (node (node (node (lf 13624270987) (lf 1785946) (lf 13624270987) (lf 13624270987)) (node (lf 169332575797268) (lf 127556905664586) (lf 169332575797268) (lf 169332575797268)) (lf 1827023) (lf 3293449)) (node (node (lf 14161240211) (lf 15570108479) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 115454895603760) (lf 1581247) (lf 1581247)) (lf 7315742795) (lf 3195211)) (node (node (lf 103914654638229) (lf 9002758782482003574796) (lf 103914654638229) (lf 103914654638229)) (lf 8781650092016033906830) (lf 16577896691) (lf 7822176171160722800656)) (node (node (lf 26940786663433) (lf 12349390886) (lf 26940786663433) (lf 26940786663433)) (lf 9002984002601856041108) (lf 68726792364093) (lf 95668786282536))))))
set_option maxRecDepth 524288 in
private def p26749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd424d46a98e66126a353c73109350676354819c8d4b1aac0ce469b8d4e067233ac6a50339052e34d814a800f19d400346718ce2001a336c66d000d19a633480068d3f06f423984890e4a1d9c34f814502e21d942ec86030e461db436a827505630be415842b385f20aca204c47508110dae23b836a86df11dc1b7448788e6121a241c47309051216239848496a30f5c5a84c438392310a61ac3011869046e23d811a983b0bfc60e431f83aa0c7a60fc301183d306e0508c1a97df071c5f74bd18cb22f4210fc505043d2fa62c78be898bb073c2484bb380822eca0a4c2f902910e9623d83a4970f0c145c34b6f897a2dba11fc305047d0916182824486ff11fc1bf445188f6114214dc30305350a7e181829e85430c0c15042cf86020b3a164c30105910b1e18082c690e301f4438442588fa1092211c47d0845108623e8420853b0c0c14e4b6786022d9a20ec47d0839107e23e841e86330bfc18c431b85fe0c6a18bc2ff062d116623d845888ab11ec22a445388f6114a22bc47b08ad2fd60e68bf4972311f45c84b9f86062e7a62dc4bb0b49316609d8c578e4e1a5e3ac869698ab28bc2fc8a28823303dc08c4c53897613cc628c4a50b491b3e3ac86ce989f010c0d94c4d8a8a15ca625c1cd06393126322823b0365311e02584df068d311605d80b70029310e2398659090d31064e98ad702ca264261fc5e10c3530f61e68b32987719442188469122206f461cc72f02e21a8e37486a2986f1dec12c8810986b178c16449b9937229944da83c714d1122e239848a986700a41994c3189aa13da48ec5410a7e12a248ac7270eaf1d643ab491188e606f42348486920f244448a816902d6241a48ac91d02ca24524a8c4d509e5244648c891102ce2542617c9fb167a0f2c5a14c2d8c6218dc30b4c2b8b1e04041d94c298a2e12a2165c3010595309e07b83b4984b00fc0fc4c2389ba13643224c2181ee0eca60fc5e3059526e660f89b9078626f260fc3dd07962a125e7c65b179d307632f831a8e771cec33fc7210cfd1cde01380608af7134c1a144cb89aa07d2142c4cb0af60a1424d81df0cf21cda60dc1cb05d6305a166c3010599306618085e30599305e0a8818a982b145c042822a982719242cc860284870c141214c1185fe073418b4c0f847e30362a6854909510c7e332831e981712c41944c0986e60d5a603c9c7127a04d45644c0580420caa601c3010b021614164421f80e6087a600c5a70b060fea195c4b506551ad625a850100da008410f86b506551bce39086f297ff128c25285ee96d3137c5b44bfd8c7618e431b81ef054206bc1224bfb8862121a5fcc65f0c392fde33281d506392fd61768bf38cbe0c725f8c64d06152fbe239865509112fb60e8831c843b01cc10e4beb94da12cc5374a0383fe280a5f4c101076d0a1e17d82868cfb19f43764bd185ee2f425f3c01d064d2f9602280bf068d2f8e23e8b6d002a05340d946bb8eda1aea0b7c473091205bc5f0c72517bf1d9c34f4bdd886e2e125edc5df0bba12a25ecc2ff063d2f5e2f0861c874b17941d2845497ab11cc0e48bd109122f4e372872b8e5a1caa5e8c1c9061d176e01580f3002905262ed8149056117ae18085eb179f14fc322449188f212425e6c47b060217b43224bcb83aa0c7a5e4c58f020209aa5e3c0b303a2039a0c7c57f0b5106360c6819f031d2ec624d8bb10a452f16266803906712f0e04084a3045a055400a467d8ec619f25e0c0e100bd2efe015818302252ef62f186449777196c30b4bb98bc2185a5dbc5f90a452ed633586ea976712741a14bb18e7a1d843984baf8ab6147a5d6c4ff0a3d2eae052817702fa06ca5d4c2bb03652e9e1938ba58a462e8e377873f8ea61cfa5cec18101be029235acb9d0d692e8639e851e973f1704097829c8dfb1bf45cec7610dd525364a680c915912dce3598b7306992e6e007800b00b92e66007800b172f038402e4b95896e008c1f0832a972716342f6826c972317040978420971f048c2d9813f0b9e2e3634c872d0eb92e2e1fa81149713068c0d082430c7a0a7a5c3c54504852e1617d81210b6a0a242e78b838d961db43aa411b8bc2115208ac11b001a0452032c0790149018e032800900c52e0626a82090a4b0a4402381f88a431494249852096ff03cc08946b389fe148a079c0f301e206ca120c3050481188623f854f06fd187e30f862f0c4119e633c86b28df71c8437d4b7196e21ad237bc7610df919ae33586f696fb1d8435a46ff8df21bfa5bbc50116ed1ce6280821c8e23029400981128ce719cc388466f8cde1ce237cc66f0df12dee1c0844496f31c043a9870e96ef1cf429146778cee1ae25bac52316e71bf45b8c7610e791c0e25d84bd14dd08f6182823c8cef19dc3814b6f87e60cca356c7610d591a3e3a6868e96db04a40968014824f04ac0938014863b0bfc18e4b6b8bc2054c22a4b69809607e25b3c2e7039a0c72186c2f706192d9607a826a8b5b016402d80148b4f16b425085a690e308d4112486190e20b4c430886308b6217a438c86d10e2116c4394b6381ea2d862c2826a96bf06840d3818a96bb068c0d4818a96b70a2c1534b59894a09940fd4b57948629541398a3096ab010c02381b296a700ac08c4b51877a0f3c4f84b4f969e2d4400c895896a3245c5a7c01b003e24225a6c1c90615) (q (ReplayFast.packedGroup 6 0x328436847b58aee0e6a37cc42f086e1ed2336c6f90cd935ee26f804b03f535e6251800f03f535de2058d7580820d126b9c0730a0a0d326b8c06f012535be368869902752dbe0178b6e9abf0c041828d5e9adb0c041828c98975f12b45d74d6b8b0a09a26b4c7591966024a6b3c06d012535960098116999b00bc6664d638b06358625d85a89abf01e41124d5d86060bfc1534d5b898e0ce601b83389ab315f4077839a9aaf009c1f78d5581ee045a6a9c4c307e230ca666c4c31999354601783329a9f130c6194d4d897a30ca6a5c583184d34c62178d309a930be42ec86aa8dbb1b2c36e430d8cae071412c830c875712941a183ab084916262c685889a8f167c2d08c0c995b02b46564d458c6218f42b94707838e02ac383848a9a8702846a0c1cb031534fe0ae85ed08a9180e32586029a7b02bc05880149a7731bc1874d398bb20ac269bc5bf054134d61218c8f0c662d9a699c2dd10c934c609185b30811181e5e586069a5f2494528820514351b4e24582890da61cba2edc0790bb523ae232846311d50a2609085b50511235e21788d692c705a40b589629a5b34ac44c845f0fa934ae22e846b0f9d34a609784249927070c64946058bae1812693c5b30b9534960908123109d348e0908d1881ff03fc07d81b29a43048c68c4d1f8052018268ec18b182e053c1154d1b8016003c0304d198ca2070c21b8c929a2f0b843a34d15860205440d94d1382a20b32648cc9119f600521a9c14f01720d4a673c12519cd34460bf80f29a1f33e45ab4d0d80f2342e2868228997b0bac65e4c6b839231aa4c8c151183d1a3e2c285a889f7073c60b44f989f2127427d468b93a6060c4c841ed817607b41214133838e11cc06a868b0d1e19d4394813309152e7601280a48d4311cc2168123173a122a062c14505f206e4350816d018a032434d869702711a86350869d0d2e19d4063813899ff33fc0ab82669a1312fc2d24d07806a077a674c54f19d134160d782a099ff2f2467f82689a0714541154d0182e2065c09c4cff8b1a115267ec02700b91c1e1b687070e5133ee0a6810f030d33d623381c319e933e607a826699ef04bc2114cf58866180e2438bcb0c0533ce14386d30c5933c61db84008c0b192c3024cef8486078c0f682a899db31141214ceb8c72090a674c0bf0485339e2db828699cb0d540ad845699c7009c02e870b8022044a2cec59d021a27ea352c6a50e1533861518bd90c6218cc66e40658056019266fc02b01491a7e235869e99b7078411f823d0c7a336a66ec1e10486336e0d7829e99b3137c025834497ab02fc5ea46b98d121bd2003c0070d71335e33786ec99ab02fc1c94cd3809e0764271821699a318ec30e4cab860232aa667c027171e005263ec5e118f932e60de8433020e32e44884ccd87ee0cca665c0f5022d332607a82ca998f127c25385a88e2f1c5c391848a998b07b41318014998705340a785ac97c702745f142b3828a0aca660c14d029e0052159c2dd056532fe0e88bf2997b054460c4cbb891632e662b8140996f18c431b861c996b148c659c6890e8932c632e85e30c3932be2dc8644995b14f41b64cab8bce0b2c2c4c5890c8932a60e68ca78cc60c72652c1cd182d328e3728ca18e56122a64fc04100b9327628a822c993711ac244c64b09110ace2ec82b2993314341134c9789860cca64ac5e102a631f2624cc490ac5324e2458c57027d32460518111030d323e11e82430a9208aa646c0ad06dd319629c8c64861b0c3463780d298e714ec1278c730ed31d442b146a38d461da2645c11d0365322601f81f6990f2ed419b46058c0a1222642c4d503ed320e091813e99031a5c0a04c7f82a6115a63ec34f08ad31ee30a840286a70d4c0434c79869e31de0ae85ed08ad31d631e842298e706ec638c657061931be34886e498db02cc1204c6b8cb20c32634c5330b42185a633cbd309113196055836c98c712ec27b4c618e6a159262fc5e108ad1d46373875098931d3c2454c0f8d321b925fdc4890e9f1cac3a74bf18e0a1a2a5eac54f048108ce29e8232979f12f426984f68c0b18145e5c7330e492ede1018a2a863f0bfc18f4bab959e2aa456086b513092e7633a8722971f00ec01e81b2971312e42794731833a1cc25a6c64b08d6121a501c545047d1b6636c872e8ee31b54158476f8202163c136476d860a31223b5c02b17551d9e1828c0e82df06f40b74765885e2e3a3b1ca03143d1d863288bfa8eb312cc5db475385ee2f523a6c01d18151d2e2ef8bce8e8f0bdc5f8421d8a0a0872396c1a517111c863308bca8e1300945ce430f85ee0c3a244c47309110a2617d828884670bf411946e985ee2d32185c2f706150c2617b830886db11dc1b646a58dd21a92373c6e90dcd1b6637486d88da71ba4369419d8e5a067236dc72d0e111a4639686908d331cb434c46898db61a22340c6db0d01001e39080068d0f1c8434347358e9a1d2a383c74d0e0d1c563ac87148d931d6436447198eb21c62399c7670ec91b5e3b386d68d8f1d9c36346ab8eda1aaa33ac76d0ce91c5e3b687168e0b1db438246d58eda1b52365c76d0d951c7e3a3871e82971d4c0a5471d8ea61c72380c7530e011b063a986c08d0b1d4c34246bf8ec61afa353c7610d4d19a63b086688e1b1d84386462d8ee218b2398c76f0c591aae3b5862c8937) (ReplayFast.packedGroup 6 0x81c1148a07045e153c7188bb3007229ca70bc6390c6618741ae836303fa138c25584c514da2a0470c8a0b0426385c37583231ce30ee42d34e17893e2df43568e17142e01e4114822f0a9e38c45d9803914ed386624f849d040e24d472e86eb16fa19ac644855106d20ddc6dc8a76991308bc11b821d142d30de52f8bc18ab6220a5b8c679064d28461bb8bb29403127c24e8e70924f18e431989271402201c1008a0b0c3a156c73a889e94032804493c6390c66249c30e84a1093e12743198a11040a2dc42ad8e190cdd2dc624f849d0c6624d401f8c891b6e08dc7378a3f142e19bc73582af04aa2162508cbc1093e1274408855b12ee284449a80c90ef60e142a8823b178e039c0e58d329423127c24e803f191236dc11b8e6f147e285c157880292d7072c07349279782127452f896b0ab620441028927191208bc11b8a110a021ce45b88bae978318e4319861d1782280461b855b1022227c1008e758bfe281a61bca0b152a080461b88130f7634cc2358bf7101d34ce40987bb05c62012500ca5f1402156c1008810978318e4319861d0942127c24e8bc11a663866737828b1c3236da699c66f1a6639ac739c25510d134ce61b881310060b743dd4bc194be156c4088205124e009401f8bc08ddb094c43a46818eaa172a337c89f10ca34cc16b8c4b10e913ae01a86eb0dea1bb435686810cde13aa738c23703ee003c1144e6f8c720b2416582371cdb02041144e6b863a312c699825703a21dcc3c282dd0f2d39a631c86330c39399e41a8e658496220a699c7d31a66227a137c4a1093a0a2c6db801104dd30de0508c37189620126c7c42f1b1d32ee0e18cba8d43070c3504cef817633ba604c50f18112e9e25a8ba69cc7008419347618c921d82302c45d0c0933d63258cf498e7195c639459d88da167234fc2db0d3d39162678e449c5f03f4717471788561c5a5dec3011779398601083289cbf12d435948eb88be23aa5eec65117b9395e1058e569c77198c5ec4dc7825638ea694c5c11a51341e1018d069a97130c6e34c9b837a326a390c2ff0e411ba632c86e896d70fbc6a5447b88f62daa72ec4b117cd396e2ad88108e7301b439c4e59804e045a67bc5c119ed395e25d8c309cab133c26886448ec310c43b04e538b6a0a1a728c07900ea0902727c39f1c9b054c22a4e4b805201721d4c5e50751392602483409c8f069c0d081868753054c1d484548757004409483aa9c8b141c25c84a89c8708340314e4189ae0d0a71fc6430c7a11f409684231c7b01140d94e3b83ce0a7a71cc9bb04e228e271bc117030d38d60e580b1036538ce12c88689c6313240ee4e2f835a06ac716c58904d911fe23f80b5036538ae26f8bda9a5334a409783e708452f462158bd08fbb041408587dc84fb098413e4e298a8e12a23a9c6590ea5389e055853906dd38960ea86650921388e03c822a9c4318cc31c86169c3f051416c8651037a117c24387270e461c943ab86d517be17440a4827502e1373640480550f1934c60e6831a97a31944693472f8e5e1b9c5e847178ca2070c38b8d3080cb060c03248fd8b060eda23ccdcd08f223f270ec03f00b91fb62c285a48fd71fac3f64dc1889237046cf4e1b8306337a70cc01104d5385e118821c9c2b01e41144e13851609a2607c4c7176123ce09d8c0f06151ff647987fc9c1f383c3ea4e1187b636845d18c0491e723cc22f88f49c1f227422f88989c1b03d40894e0b8d72024a704c4c9006a080c0ee4e078a1a08aa702c00d06651a96352836c9c07009c1038dd09c0300bc26083329bff143429a457d889215f26fec5851bf703d41364df9889221fa6fbc28b16c537d66b386b906552e5e0128b96866f00e4266833691bb11242fc88dc8f6717e43d94df3922a173a6f8c4c307e235426f7c47d08fe372a6f6c16b0fa937ae042851706ad37a62c2826c9bcf003c0524de58eae173a6ebc2591bad378e15a82f09bc30ad41774ddf85420a9a6eec02f07e6045a6edc5310725376629885729baf195c29c81c518c33184187474f8e9e1592342c6850ce1375632b830898c33184371447988f211f446bc43711ad374e14082a89ba300fc0304dcf85160a926d5c0f7076113ae2758dab00ad373623c847d0885372e02083408fe3197462e47eb8fe211743f54dc989fe368e25a8da28ec311cc23385970ec224542e54dc787d630ca5dec65b1779335e66b84ea9b8b16d467946d78dae0ac26e1c92304ea245a6e0c499073936fe2f084509b7b01bc0474dbb899200d40ee4db9898e00dc19b4db7851607e2683c4c91a0d36d6145826a96eb1704694434b80de13fc5ba834a9b670bac27d4db18d821aba6d7c75f0b9536b62c185a88afb03bc2be839c9b5709440ee45238a02148a6d4c6530b960c3c3afc6e70ebd369e25385a28cf319e437a4da5889222326d1c3291746147a6cac4b91b29368628087589b3f01bc224834c9b3b131c2754d9b807e33f237fc6ff0695366625d83f10665365e00e83290cfa015a6cac56d09e135e61808303060a089c6bc82249b271ffc12688049b23038467e4d8f8246349c6c6cb8d0275362e0fd803f0431357625385a491f7357447d4d898b0603dc1f783b29b0f1ae46b34d858012004408b4d8386020c0c1828d8184d2099c252801103f535fe28b8085045935f6282834a9943))) (q (q (ReplayFast.packedGroup 6 0x220439c8dbd0002023c0de8a1514fe01ac0348c150d4a0aec6454de1953213a44034d978122157c36083110e52036c6cb855b013e028474387c9020a26fa3ffc77b04a21ffa2afc55f097602446408e73041a082431e8869049e20d46f0809f1cbd3a8e00e8ba68abf3a8c73982070abe2a645048a1114ea133401c855d03fa013c434824f0382320e0ee86b10df61d945e2455f81223a8c739820705a2156c5058a1114ee00e42af81fd009e21a412781c11c620c2c35886e10df61a5c5e2842f19053a8e7398ea304253a960e48ca29d4721a41278e3310693a861bb804b068538ce0f082a69b2f2a6449a8205100d320671987888dbb0e4c2a78e7e8d83201c12b87888d5f00dc6cb426f897a12ec0fe8a45026e082c50889ff148e133401c86af045e09bc0ee8a4d0d621bec2178bc48d5f127c24e8551070a2fb2137c427009e294c2ae8a55045e077435886af0de61b0413780c304b6070418586e1172a3202137ca5314aa293c71085f904dd04de529855d09c6083c49281d91d423a8c526813710d20a2436e830a9d4715742138b849d43083c24f849d1d463a8470b4ea397da3a860f088489d3f0e3c2224e9d94a6156c5284e739ce6201a74dc2bb0102323a74cc2bb04553a260e08e889d2f190c320826b04d20adc07c81b29cff39fc3c44e9580f208f2749c1051d2331642454e8f85d209b2746ce8d049e09543ff4e8d900a092c4194e8b8276065c0b64e89886e328a72fc6390c8218cc05986171cbd3a1e321864103062dfa394c7291d0b06bc0734c4398862f4c3744ca38cb2328c374473b8e76015a741c1d117b13a0601b867c9cff094441a4e7d8b32224a388c1830e2139ee00980a49bc3390c05980e7054e06840e58de1054139de41a824f10d1397e17882f5012e060468a8127054d2fb65f68251049e1e1a5f6c83304b21e022fac0a105e909be43b82590f2d087e07f83b6812b04140624091843e09bc31980910c7202542fa84bb0c322fb44424df39be6122a6f6c12f03c20a7a5f6c4bb0bf629522fac09114a1025652180918c66024425d8a5d012a17d443a8c4b0fa60b9444f85a11122045408689be8beb12ec73d8a5c812b024425d8633012a17d45fb831d1896067c5f68ded12e9383e08587cc9bdb297431c86330c3a37b45494bed8c7218cc1ae861d1526115c70745f58122025425d85f512ea297431c86410c661874549887702d609643ea879703962d745af8d15191117d604880950976297431c86330c3a21dc12c879701c217d2394c49f093a190c49380e708fe02cc2a84095897629742ff8a928123220c31c86330c322fb4394855d01222fdc18e82a3036a397c44e8857086e02542454e6b81921e22048c6390c6618645f68e6b0bf602426f2c5b50b9d025639385b51bc9024631c86330c322212000c09500020242735c7291536083449b8209141a00d438181fd095621a412c867c8e5318cc394889f102217ec1708875063a07443ca805500c624da394c6330e52397e2ff85fb152d2fb631c86330c322fb4530467d803a19f261bc0410af52fb661b88848e53204c394825517da21da61bc5f914b52fbe5f7878704aa1dea5f7c25704b2201233ec0570cfa2f9a52fc915091517d643b824f04b20b7c2fa87970faa02cc0e580a101cd28061958ba31cbd1ca640982570f2d09be10f872904de294a394c4bb153109be52f8a9d0c7218cc30c826f113e17f454a426f843e297c31c86330c3209bc54e8a99041a12845f78a170412190c320824f04b21ca461b82390f1239ac17082df04ee09cc3ea89c1140228fa735c6390c6618646444c37893e12742a882290f02210c05a807905c6039c0e587c08e5330dc68987290f820b8c4214c37986e390c42182d71061390e059823c986f1e5c16b878497df18e4319831d0546067c61b82cb16ca09dc4e04a178b3221da500c15103962d9414681b28e530b340d4823c8beb0b84421426f8c7218cc30c821f14be2a74137889f0bea0b8443a45f590220c740e8879500aa018c49a426f94be09bc12a82e1102509be54c8a5f0c6614dc1378a0b10d22fdc18e81d10bea07fc72189348beb204c407877b0bea17f45f785618e521cd42b0426f8c7218cc5008a1710d20c740cf82cd1cd609ba10fc21f1cee156c319831910ea290c73dc2e11cd2227a73cc24d108139de10f8a529ceb21a417088849cdf08dc2a84c8999120b8416988669913216416d8876986f297c1398277147e37ec4e04927833e06a407342af81f209aa137c26f10060abc51f418583960612337c04106850cc62a78e40843f249c0fe8c37043e0cc42ad866f095618e4319861d113e17ec2ff8973152e281c26184c914d200845b8ccd7064d19be250849f0c7218cc30e866f113e39bc2ff828b12e62d940c689bd02ca1f4a198c21f186e25dc0fe84e30c7218cc30e8a9502d63224505821316e2130c198832d153a17f43ea8893031a0f146aa8a8696e325dc24f84ab093a29b41b3802106e615445d9822f14ee00e45b88e30991305ac24f849d040e24d40648019012a1a0c3448b7d0dea397453684c306b22a7454085fd19121e5c70bc3850aa12ebe1bb8e40843f30dc0fe849f0c7218cc1b1835d0c3a385c2ad866f113e0ab42ff8a6914fa13fc5d7873d0e862df435686f3043e3974509893100f2) (ReplayFast.packedGroup 6 0x1bec42a4601886e070c37d848b0f061c943998ee10f862d9c5fa884510ae16642ec86009dc3070c245872517be04147488cbb032e05b6064816c9cbf078410846c1840a158234cc84d0df6223a2b0c9bf0ac22a6a034c06911050cc630086270b9501ae198806a850f21543e98121050e06dc72f40698d3201a43604e5f820a04ea034c38f00d1158613a8a3c80d31a64034851b0a6e201c44084e9086e1582633c59911391b46403824b10691a66368869918ce01a425c86330a6e397c18f81d5054639fc2a78491084e14cc0284e5f809e397c4408d231091397e151821103c239fa394c79304a220fa368c38f18ce18cc7588e828d33319c770872900d212e410981d904320a8c5fb81d50c6614dc3c48e7f1092397c0df854f02421b442488699084e04ec028810505da1f22770c0690972084c0ec8c6704320a8c32788811c6f3284424472980d2319c0e883650e51319e63388828ac3070c2b04c6799020e3c6334ca38026053c71b4c679902319c034886901c214cc4408657009e10dc65d8e891946040c168818d0f913b7e0908c92994706ec442843705c6328a76ec4390921319e633888282df065c0b74edb834e0a8276ac1211ca5319e76a8e728dd3196463386e89db31944650c1c319413b5e32a848a9dab3b4403484b91da7084c0f082a704311b4e43981c310e6211c32a86d299430a2421b8ca09d1b2fb43ca8e799cf221d26f0cde11d1a21d412388409da339dc4414ecf825a07ea6cec0e903651cee39d8d9c9d9b03cc0984ecb87ea1102743c02b1d0d3b2604f81269d8f0afc0d945618caa15842454ea989161c9c39186cf0e0a0dbc7544ec581fa06ca5c6cb8d027d3b0e1c788809d8338cc1094ebf888a0e7c2214ebd90e63aee127883e9d7310142214eb782ba05541da4eb58bf22212759c8691d632204757c2a30df62122756c4370ca204fc5c685ca9d5704bc14f4ea98512212a753c31f07253a760148e1c9d37396474bc01100b91e2e43582590f153a56130878480a321e43c48849110a0bec2da812100a1397e14488489c7f18e431982eb0c3938c664088829c33211c12c87828fff03f43ff4df39ce6220a6f3c0ff0769378674688108a4b18cc0e8831d012e05ec2924d359202115a292c1d10c663a0c05985251a6934063608882987710e462e4191873e34fa0a0c5d10eba1a6409ec141032204f2086c10d187505d60dc846b193605d4393872501921a5c5ef8d009b87065c0b84bef982a0d9a292c6390c8218cc31e85250ed905d62358c9b17c205d22afc55f10221e5412488408ddb2fbc40886ed0f291a7e325869e9b630d0c05d823c86632e14025833083bb133401c86b103b9365e0aa85ac99171ab47184a37871e110a4dbca79136e09d451b46f580ee1bd2641c76f05412f9601e842497bb04143de4605838618125c2c04b03ed247e48f8201126529fe49781ff140919c6546855b151d0c2e3af830a829702dc74a41099b8624da074c1a91d3608f2028c5990c9202ac23b81bf0b961d743aa86990db606746a486ab027604fc1b680e900e2175c082810900a2052c338490182ba054c17947ff856e09b237dc1c3086e16d40908651120101ae03586fb0ffd29d61cf83f89203122c39387118d2e1b3c3ab87108fff153c3218641068e2f9400789008e23394c09d82750b9501ae2a7806a8df7153c32186410826390400780bb0df509fe085859b04fd0a1e2da86930d321b2c3ae828704c22194174889f0c9216642e54703886e226a36ecd1b04510dce5468201140909be01f803d054104de32881c3086e122a048c0091bcd01a64418091095618cc0348e9d097604dc137831f17b23a0c5cd870914a629544b4839306e60da45248599069509be74e82d104de39ca09bc0690c661b7404880691d3a0b4409b8e728dbb0c7c74186dc8deb05ec052455f8ffe092c12b8780871300ac388406980d20e2410684f8871301a4048855f062213e40fe82a304121bd439484e3093e127442485b50c9e1c0c2a883891102070c21b8df28e07030c25d8307093e12ac1178e4304b6388c36182e90de622142cc870317ce24da37ac4bb09c61bd250acd490ea928460828d8e9203012437dcc8f175208f237ac64f109239fc17d85b50a9e21e423b86f5072614dc7128e21084e22142e785990eaa2a5c2f986aa8deb18e43198a9d0b32185c442406b9c820cfc00780bb1c7e323c15d823c80d301a40fe855f0546024403582070dea156c5048a1114ea157402788491a46220437d88ff871e1e2237dc4cd007209440df8c828d631ac437d8bc48deb02442af806900d62844103804f054607f41838a9914ee282c2638039093e12744248d2311021bd406183890aa208bc0ee8db104b51bd601c84ab0f1209440ee86b10df61bcc5e28405085e2a3c22083b9065a0c8c536406b8546084c0ec806b0ab615744248bdd170a2204352c4271c4901ae10981d905460c4416884a1153224d442482890da21b3436d86c700d61ca406d8e97147e098442d82e905ce22143e48599020a09fa035c5370f1239fc06480c70a9e25dc43c836d06c6386453640698122157c6cb8de10ab60c4425586c1100e0374070824b12ea01a453584c31536166c196887a80d320d42a78879018623fc48086430c8214dc01083270dd61bd41c78b7d0d12)) (q (ReplayFast.packedGroup 6 0x185a12dc4290036096c2528553094e385a12dc01b04b6149438b801b0df613d475e4717905e093c423425b84b613d61c7842884b718cc292806909ea096c5fa8b670b4a09a43198b6717ea006c29b864f0e2e193c319842903a20c745b38bf505a218e43b2c4370386122c37d872710ae1d943ab85991c9e2f44427476590ae211442885990bb21174301425b8a4a096c44047558056044a396c5070a69096e77c8849086e193c12d44f58c6610a40e8831d05a2149400d80690a6e13d45fa8b670b4609a432786d30e2f20fc4318853113a319c17e82610bb204842da890519e51b4e21b81c30da6224c1b588568da711cc2cc8cf5109a352442f44f58c9e14940358437038613d43e6836b0f8513d6319842903a20c7432782d109ea1a62035c88f0fa2214c21a806a86d704842da836a8da324542e646cf8c7218cc30d46a585ca1a9235ec1b7090e1c9c392869717be370c09d46a588d6166433dceff090d172e26784f28a4b149400d8e768b6f133c27845258852006c31985250da115d612787c08a9320e4127886c8a4b0a8c74144f58386041427a84691222065c61c4503874a1e42273c54b1c5110a600d8e7e806710e4019401b8036151444142fb825e0bec5ba405190fa10a443d401b80360e3c0284095886a21ea035c1210b6a06dc1b540519902006c352801b00d6153c29b8c8110f21e243608bf708ee2124168812100a22fd417487c9012a216a117c1c1045d04963ab81250b26349a1b5c10b0b36371217dc58f0541096e09081c31d25024e34180928037006c440422f820a0b7c479405783c2084a019c3a10842107409683428037006c46b81c31dae1c9c3ab85491a4a19542db8c9300d607f42a7822f0a6e015c061803304b619ec75286ad05f632847048de485f7070c292884e80af1bec70c401b880a15240e186550b6e01ac0fe854f045e14dc17d80c3109204846508d230b6a10dc65c8e91006a1c9c00d875700ae173c645867a84b7195412d88470da61af46918de50d5a36ea17dc1c30caa11cc3c58e190b6a348c21b82fb02423b5c6508e910e4e1c8c0ee803500361d5c38286ab1c4e0dac02b8de50b9615d4281867b09ce13943534549838619542db806b0a921534034863d03c221a474484a90d9e149443e46cf825e0a8413286c385a6216a33fc58f0951180613385908b6f220432a85b70a9e01ac360830703fa08bc29b86010186096c361867f0067235c0e18d2519263a4400d8057006600dc01a8ea88c0316dc46b806b0d8218cc37d865503863494748848b0e4e1d5c42785b31a4e173c13b855b0c011b061518ce103c21cb22dbc8810d9e18f403585b70c660c1c2a786c1086e193c0e1848b0e461c1438b47199942348c6698de48e2f1bec3c18e2710951b3e4408405045e01ac0fe81dd0c9e18f42db8e368d833acc74145b7854637b2204c6c1021104962db81250c7218f438c86cf0811188e13b8a90827f070c21b8cb9027e1c9a2e8c2751471149665c87270eae10dc0918d2704ee3a4227ac4330386041c62c891080d71514441806b1ce5065621981230e2e349c1e68e9082eb0e84222414182160502035c5d10c663a0c0348d0100d6220427a854f10f211dc4038545110618cc15484e90c9e06547438c5d10fa05d43e441958c6614dc213843910fa16cc3b285cf032a06dc3aa86ab0f922d9c5fa885b0bb2221227ac5d1100e1514034854d09ea013c3118bc7020a14943e4406b80d21744606854d0c66074418e806b0a8a220c6808e830386195440382a909d210dc65c87270eae173c2d9887d07422dd2743cb9107423032680c5451106174403485450a9a201c27a887b0216188c08584e90c9e10d40a0c59b0281339e5b684228c4718cc0e8831d0166188a204c40919ce0e5412f85908c47013c1028bc71d0e26fa2e8c5451a0117362e886230b993c161d083f89e0720d412687889d5f3abc3c94f01818206ca241c5990ca2120a6a4c5b51a9120ae2cd859910553b9e773880e9cfb166c73e44839dfe120a772cee50f753bfe39387250eae1ccc2e5862718253bf63c682491011323e64788129df701f41144ef98df61f0a77bc1a708493bd63ab8733066316641984eef88863bbc2224ef3845201f40734ef187ca10920bac1b70ec901a60ba839100d13bbe1cf8b749ddb08140ff8a089dd316847104cf583861d842cb862719e905d63c4817500d21514774483790d6093441b4ee990d2093441a48779086093443b4dc79d5e371c74488689d5f21cc126883e9b8f0b844344d499a921a026e2cd8d0b95364e15a822682eb3ba40ba806909de0e3429785430c7a364c1518dc71c821eb421b8a4d088611141968d290989364e3d6879d8df61e7265cc4370ca2122a0bac1751dd131a6324888710c6214c23b85d904c204846e2417580d218cc1c6888102ea1f240e68eaf17b105d6034838d110218e43198175110a31a443d878188d206fc328816f019232e20bac10505ca05d20b7c105086e19440b78e90848f364c7768787048e1e02776c77b1b27364c129824910653bae09782a09dd3201c3c480690a8a092441a4ee78f26092441f4ee58ee609243e04c8f8f2e092442146078ca216642358c9b05ca181a0a5c14b191d1fbe082810b0fdd383e0828e0e827f048434b8757027e08146f24ee39136) (ReplayFast.packedGroup 6 0x48c5c68d26845f10bc1174149820a0484130814502923b5431486d70d990b9667388d682e30b940b84a3f84320a441094a158b3219240e28d170ebe349a456c7b904251dd60e081b70ee90936450824d11591e960e4848a8f371e6c3d24a118c8619042cd8c4f03f5231e07a8754915704041da48a3808a1092450c8cb04a2228a3dcc02500b90cf619e804c8f6f06dc0828e8a8f371e6c12787b88f43159c38847998f6e1e843cc47b78f6e094412688c68f6f228412c88aa8f431e8412787b6915310dc21788a893bb03dc1fc494f8ede37f41fd4915929e03244cf49118c86190407c8ec4920b05646cb48ed853a081c1504837810220da464c445149921de0e18eac90df16a430b4863886e10bc476485f8516084a42bca9d10a3270413a8a3e909f194432988c8908b02c4026483b896a3a022cdc0470b3520de288822c8fbf2d6c10947cf99ee235a3e5c4bb0b6d1f1625e85b68f83135c19f478183423a12383c49d0e0d1dce007800903ce049c0264765825a04bc2cd41758c7a05d42734719836e1f7a117c123045d1c5645f8ebb11bd1c4625c85b68e0f127c2a846d385be1fa2364c4b50cf9166e32186390c8218cc2cd46a598120d9a351c07700ea06ca34ec6430c8208dc11c8d9c8d37190c32083951df62ea233fc0fd056e099a022c045068519ee28882288ceb039c0598de08baf02040d9459b984607ea29fc4370f15140e1fd84030b061692241c3f9085303dc08943a98742110a0cec105036e19242cc83a8828f051c0ce41718bae11940a3817087c71664328867a872b144411342fd8b66048c6c685ce82eb05d4212425b824216d438841b588d21af20b6c2f1031504e636d86e480d7135c7504033838e122a00dc06b0066006c3198c3b18ba04e40b641959e0621a209cc4270a6e096c5fa863316ce0e3444a889f10ca11d42d986490b3206d200dc06b00660e3412d801b032a04e2143c4a5094e15420cac891086a0c7c5fa889f1cfa1924085838f0abe1e5415181bf07522152019c06b006605b61c6825b003604e673c838f0f2900ce12d8069050e00cc441853f0a8215a4710859f095100ce143806b03aa096c31983e30f9201ac5fb831f072a0a8c1c7816d020a06dc2a085430a7e006c034863d027219246c7887d006624720b6c1050a82150c29f801b00d2166409cc1b705a2210c44588570f2e0bf423b80ad024206540a3869b0cea1a5c34e816d02710e560db806b00360e3c64784290c9228442a08543003618f41ca80330f1e202c124883a8853166464743e38fa6227c0db86490b3204146c78edd112905c60b886a318250a1e035838d050d0ea609085b51b890e562a0853f00d212a2143c06b17ee0c7c12d801b112210d4143838f0abd0a1e151828680d701ac1c8825b11050b4e16f82d30f890dbe1648e6d059509fe0ac822883bb18e43198780836b285469341958952226448083a482eb05d4211406b80d61e22092c1c3197224540da406b803601ac0ee8eaf0386091c0fe825b00d214dc73c8543106e02ac65c87270e461d5c382836f032a04940da824d108d07763c4806b032a0a9a092c1c319721c9c21b8651105e2474650812503b9065600d8eaf04b639e403484830752065413f891d10ee14c4214427f8036371a0cac01b04b639e4034827f032a0b4428141958036096c73c8543086e19440e186390a6e32e439387230e2a1d5c382827f0cfe0934054886d10d6042c2cd81950e0e0dbc4378349066a2dd463f839510c20f8a33fc83105a620ca13fc1c319721c9c3648e8904fe21b2281c63902a20b2c132891c890710dc3288ee108b30b7c43443a98f8e09343e0414985b20312035c88100d60ea40a441b5886e194438c41498c660c641688bd9039a067c328825b00d210dc352853f0a8205243b984a9020a140c35e414984b618cc5ec81b5033e073418c82d10d4a15042a1853f086e068432880690c7214dc31e84830da63b8417487cb0f8a1c1c65c86fb06921c8c3e186d5053a097c33f814908b21f3a369cee10fa9120e16886510c7214dc2f8878b0f961c1c24183491a6a34aa352c4370ca21e5477087d28a07117c28143a980d61a943198c4b05a22d9c5fa86510c721b4c1d482a30ec90ea62cc84370386006c034855f0a7e15041d4878509521764301845d0f22054c1d243a98036157c034891d0b3210dc0e18cb909061c9c22e875717a22114124880d0752202a422c83d075220ea3bdc19f06391a9600d86a51dca0a8c77c46a5886e070c328806b0d4a1b4c42282a30ef60b4477087888ef7096c3bd8ee2908b006c03486390c66157c29f85410952167c3c0c5310c2d1dee31c853117f11b4e00d8c8f0546189637d885680d718cc03581cd17b2312c1688b6717ea096c00d85370c4a226c41f8ee7113a150c17e82a318d1189632886d30546211467a8c8e80d701ac08a836b1c1e11144ee406b80d60dae21a8437111d01ae3bd82a3003618e41b58793107e1f4442981bf01520bf4082806b02421894324813b113a1a4c36586751ca6050c0a2825f10c60ba4165436b8ca21e043e687c303860daa3c0c6990f021e72422cefd10711dee00d8ee7086e3b9408281bd0ca232e465d87271b9a1d5c3c0859b0b9a08143bd478b8c9206f4352452586862dd227acc57090d10a631c86330b3e)))) (q (q (q (ReplayFast.packedGroup 6 0x12a428682409d8f0a547634f419e8226ea7a9c5070a1a31b26aec49f1ab93d4668183130c893d3e0808b909e9b160c1da4f4b863a18bc1664f498b820aa27a3c9ed07a227aa66bc3230992335a034c243170e01a43964eeb8a1a3baa51ec9bf04e228f27a2c1a304852c8625b84b1164129464ff820114a13bae703822700fa090a637c0b304852dce2868e22968f201c02a87888d7f170477546b78cba124212ec6b70d7e0972371c0e517351a461b884de8ac7129425084f0899707e4265804304810db61b8834285ef0da46dc414783c2090a069c0ab03760bdc23b8ebd1bae1b940a386e30e6a1b9436d869104b2195c0e285630a7202ac256836d01a613fc0458b7281a331bc0684173828a0b740b941df83be2e7a5a2cb450ab62d1a600cc010b4939861188738995f0f6c730447d88fa32ba7a1c4a5094213da3a8c3b9022a3672370c2590ea118ae09785c1173e0e9e15081e10555064e0ab83a708a5035e079811681a303440c980d68b9f193c37086e30eae1cd431585ce93af0f4c1e889d69e833d041ef83d315213d0654b83d915150c36055830c9e7f178c32e8db305d60d9430e4f3d8cc60c6279dc4df19ed3b3613a8a2e8baf39b45c445ab8c1a191216dc49d094a16aa13dc2db04f50896112807d0bad1ae676681b2811b1ae40464cf3896233ca79cc4a3093e13ca79bc4a3093e13c279ac91d0ae53cce064808e9e63004c77ac00b022539662698d94930f0dc461b48ef81e639623a3c8ef12b605a44c346df880210f2362c4071ab5193632687470dc23bd436f42b18aee0e7213dc2610bb2166415886c504f53cbe331857285631b2c36a82b09e5b0ba460f454d860a15343224de589a60cfa0adc15b1bc901ee012807a9e57074418b4f29897613c2793c3f108893c962c085831c993c8e0ae85ed059537960ab8014970737945c18ed48bcb17942f484a89e43150c2db4c9f8052327a78fc02f07da0cca78ec027193d233e01683328dfb1bf419348c78306231a23ac47708ea233a03dc07b00293c6e014820d00bd3c663358d5a9e2f197c18c46e989fe0d320e4c1c90dd1137e02584de96ab2d540fd44df89be0d0a78ac373144d3c4e2cc88849e2316f42114d03857a340a787c9b504ea28d2786c545170e3bc6778823e9e17128c24f84f69e1316241344f07801e02dc0fc8b868b17162c2c386449e0716e4322858b08493bfe1e28a649dfb0f245424ef1816e08aa776c57b09a601140258b869dcf13540fc4ee58b0215fc3224ee1841230c276ec5e3059d3b5e0878111188908ce05682329d9312e427845638a72158a762c1c51a76035275ec25918ad00ce32a80328c5718ac2b24ebb8396061a759c41900920d12757cb09161e0f3c57647c1867e1f04756c4db0c893aae72a84f090df127c253886e9d5339fc27c4d8988f617846c486169d433364121854f0f8121be2ef886e9d270054622803f0485285650a88249d17127419948fd880623f41fd4e879a76034a742c4a50b513a0625d84f1094a35826d3c4bf1b4e14d273fc20f1cf313542784dc3894a13c23c6c78d10da09644484ce18e3a11c2669cdc319c2334a739c4a5008936766ce8ae7161e0f844e94e6f87ba2b8a40dc8cd0f4e235445c881b09d2375a736c49d094614d250ac81d0efa285440a4e5395ce2bfc1e589d29c6f18e43178572990704bc67b8b91170a320a3b4c4ed09de2f6a184c6570ed20c226c6c20909f11cee01b855b095a081439d48ef82ce05ac4e448cb8caa192c46547f991de23d423287f8991b14446c64c6b8a3631aa3bac1bf0ee9213e327884e85f7170417d453d8a7a32321d5c5b9075538a62f08c7e9c3317047554b8589be2e124c8c2eb13212f960208be48e9f1d3c76b4e178046372265ac56719693826020803d1bdb10942214de789ae12a26e6cba30645371e006801100c1370e66983d507ae275a6ddc4d706fa19ba38ec71d0ddd36766ce89d707b6272a6cec3df07ba2bb26c7c64f1b1d365e05980e697f713640fa4bb78caa2fec2b1491f923e2eda6c6c4d91cdd35f64348753110135264008d23101d34ae26b83770aa11d463a88c7098730f6c1944c13982622fa3a8c751187101ce0398d7c9a4f0f041e98b4293e30f641e883bf13e12f2e5e588749a2f29a44da816712d934064b389ad02ce28a248fceed123d33ce25b8a9a99cf24944ff820314a1338658483e113a1334e5768ae507b2272a5dbc921176e27f265cc13513a532d62678b8899432dd42214433886622e2649c437104110c640d84311041323e2568a8c991708dc33d48ab8b1e22aa640c50100da32d40474c6b896a2faa169c2d310d131a6205843c8e33070438c474f8caa1d3a633c4451de2110a624c6550386312238cc1c30e311d7e329875f061d2f2e5e587d28c83190c3208de698b327c41e489ea98af195c1874c4f8846235a61cc6570ac5304e32a8c4897f310dc45f4bd3839219642458bd318d52f463a88c7097970b544324ba981323b2213fcc3504fe307a450c43711011b6622283a308850ace64d86d905650b9621382e4885719442158a5f17a120de008815e8c07190c3208511045a20dc03e81b28563394c0cb82b0849b093412c88a08b2f165c21884670c052e365e58c128ebf1d7c2e646d79736084a0efc76f16e900e601c81de8c53) (ReplayFast.packedGroup 6 0x126679e8e3b17361c2222ac15b08a912562f28450880f03e4098409381260ac61068fd281270d6404982b102062924527836306c225a42e58a53003e01bc27f8d6881270d6404943a59bd630a469f83a51afe13c40d48b8681270ac46a683b9186e00a452a8d9907d60d8c1b08a490206291c52785cb12d2294c5268a4b0892007c03784070732024a158cd4d1fa6083415889b107ee2952158cfd3041608346a68c3706b229241dc836113fe291c4d88a4f14a613341f682b114950e7624c84fd073a111c1ab44938892124c24a8d9f16f20e5a1ccc6f70e1a1ba400283989fbf2db420f4fdd8a1a364a7edc09900293f3e58185f916112a8e5788aa3099a3f3a7ecc58904d5113e2278fd78a260d5a226c44d03593f562f284569fa7018c1c884f89fa313fc6cf4fcf960e2bf457a8b0305622c227e6c18d0d531d1c3e44673945e288c5168a290562289224dc76f18ee2fa2158c4b309fe11242bb86a909361c0433982b09f9734f400a83b701323f260ad8355010d172e4b48a4f02ce26c202fc4bd0b9600a41ac838506fe02f402f45cb8a86172a799c0191e653f1e05c80af072528ce0e58d14936728cc4d94fc5856a1dba7e1cc4504893f061b88c469f7f011c02181b29f7b04042c78db49f770afc0d94fb982ee06ca62cc4210252045a4f9ccc3031527b60138b7e93cf31644f689f307b6279a4f6c3c3078a27b262ccc5913f53ede2f182e90c353ed617f829305223d447d2c0810365370e07185da8b4706cc6608b7e8b03168c6e1857f0b0215ac2b886449b87370c2d1447988f23e92024c4790091135e23c84d69f3711e47cd4b9988f22e6246dc47911b53c2623c8f089e0311e47804f5988f23d627abc4791ead16ae23c85aa9ea311e47a84ec788f23b1a35cc4790d71035e23c80d6844b11e4112454d88f21532477c47911dd3c0e23c8f029c5b11e47164eab88f23aaa351c4790d45162e23c858a9dcb11e477247c188f21f025aac47916a938d623c8e349cab11e472a4bbd88f22ef22c4c4790b11344623c8d109a2b11e468a45db88f2176a07fc47901fd333e23c8cce995711e46554b8f88f22e3a3b6c4790ed91dae23c876a8e9711e43a545eb88f217aa5bfc47916fd03ce23c80f28c8b11e432241b388f206ca10fc4790b16087a7d9c47902ee2dfa7d8c47900920d0a611c4790c12183c2958c2309513eae28682271f2e31da171c2e3039113ce25284a109e5080621688ba80db080403644eb897e3eaa036c4eb0e99001e0368035000d398615a82f2800f001c730470b80121c2a6e0c6f70e1a37027d7c0a11d193eb601381129f57143430a853485631ba400282b0911b224c22e888c9133119c22d88988247048c7484fa9876a160c2ee861a9f4f14a429784a89f4b0bfc331858a9f47084403145b98b7204a420f4fa189761fb27cfc6bf054d27ae4fa8b5113d50d1e35f834696ef35cc37b8b769f3b13c41094e3d897214d2024c0491c793e6e66781869f3333040c34f97810a145c1144f9588f2308a519ca6104ea28ca7c9c0bd0029165e0e385969f230fbc6b145b9883a33dc2dc826a84bb097439c4f8f89aa134c0268014908b211400a4f8d94ce24bc00e8a8f1b9229ea756c02f01ee0fb408b46b18d6200e226bc4d71d593e062fc85209d9b023419444359d9a28620d6c1ab0359050621a8140827f194409f43bf87a20efa7b6c53b1ed91a760108324845f194c117469b8d3a1a6a292c3a10a491e960aa8f808cb319643d24caf896e32ba465c65911950cc6324833082930b640a4416f838605ba34dc5110d35149625285249a4f0f646934a1189b228427c5c65d17ad1b6e37286db19593e260108d669dbb3b741774ec581563b127c3c6bf088131862748c608dc307143704f85820a015409e4f83839e061a1f1c43707c53e0613182ce9b23102c66c4a0585960b1c28a8e148407080c5024b999b2203845cc803d00761daa46dc5690ade3b92232c8e10fca119446d4f7f896228aa599c9d113ae274a1dfc3d5077e2cca620c3d1079e0eec59a48f188c611b423488f08e8f1d1c6204c618cae31827bec6551d211cbe32c872e9ef70dfc1c94f798c6e186a21dcb7508753af60e08ebc8e5f1cbc3d24e9183863a427bbc01b0ae53dd622183f89ee7197c7414df5804237d27b8c0b3028d08ce0ec823287830f0459946e18a721b827b7c3bb13cd3db632b824f0ac906b60d686449ed705441634b939726114278ccf190dd500e6266803894a3294450d4f69852607e260ec1cd05da30723bdc65f05d21dec60f4f67834e06840c44f65967e2cdc1e48b488c4302fc3104f639bd21dbc07e811a83bb07742b94f6188721ada129c78904a621a27afc38309bd26be7af89c304e626ba7afc27104ee2902720cce91c82090a7abc645089616aa1c5c38b09be0e140314e67870a137a1c5c38b008233a472082430166018a1c5c38b00c516ae2c583b48717201c00d838b170a16ac6f78f2f1ccd37be1c88f568b572e141c58a51003616ac1554d7589b617046ba45ab85fe16ac26d8f491ae916ae6f78f5f0b5612747ae4f5f89463d761c2866e8b5716ac1c885348b57197c2d58cbe871713e41c58c369eb7010468f4f0f9e1e29ba7acc5070a1219127abcf571bc13c063518f009e8b3d1418e4f578dda006c6374f55981a)) (q (ReplayFast.packedGroup 6 0xe3c84a4d73a0820a82690cf9509512de60c687470f771f4c27487ba94af0e4403149b589fe2de2405cad5161209dc4e84677946a26d41388a56843b087433b8d7286e7235c1b9880f1a42202a3fac4810fe9176e6bc85da9847036c6e1442d8a66308a091c42d02453ede1ec901c9ea308d48184f478b1a42aa47ac64f11e92d360de8b4c80bf017c0494ec78cbe3eda641c4a107692cde17f8f5091e707044794b0786063b1a559c5c1190527ee06081b2931f0f3c4c749e993d2406c7a349e9966e2cec1ef89e8931f0f544fd46b5960e2b9455986b5131d05c60db81709e2309bc7884a3b84e628ea853cc85214d409e08287da966b0f1c8138b348a4b110c29284448db3110c36c8b74989f109c6274f8f89a2134c222844316da10941d18f8ea11b03f40d941c9a11a20840e4881482ab0554819508187422f9271cc0610082420212ec23104b90eae13383ab04d1238671c8a58915f22bc470505f9af6084a812cb6d08411fa648e905e8fb3016c2d68b6d01fe10923ebc7d90fd209ec3eb4c3d810208b2617cc2f204a30f44f350b187f603fc47e404d96da102c026509d81ca03740d946c390d24274848447d88fa1912326c8690d864242170c2e10c9924464888266a15f212437d888093ff212476f8880924b286c49281ff13fd42b6440872f10d142ae15c8268a1533efc0fb409d812e027400a5057a0ae24c2853ca7f144d4296102892ea147110c22283e916e9428615c8e2c94670bd451982f0a13f04b45f1509d85be1f2284dc1bb061d42667728d60a12f17843224203925e080c54646d385c21b4a76ecedd05e9425622185c118cd424e4348bd311013e5647d8f949a5b3924696509190d23a94440508f8d7e2e145ba4d2d970a34dc19f489788c2225a232cd2d08c94236412882108d61ef2845c18b031a009c660415b82b6114a844c1a7010e049a046c021011a1a72843c2cd02aa3f641644f118606049c00a81b301fa0a823fece350ff93c0e7818f11095125660118958a10b16f42705059825241621d6c3ad02351fde18081b288b7116c3fb508387e2169a840cd1b05c941fe041815b06ad32e665c8b02a0fb1ffc150507b81262f3c02f50798a2a191283bc81517a620827ffc2ab1ffd3cee79d86bea0eb235c3e784df0d7d3eee181812f1f762e7a839c44315a941c6007857a9e0f3c1c113506f88021112836c023135932e665c894481b3037c06c506b8b82110a6b7c6a31c350a260908d6f051111e617f84791dca10025c0c1af1702090a74cc0811d3141a604283669a0b34145c3422384460ad4833c5bb054140867729020a0cb17041535063839a38ea830c5c111ad417e28c84a8a0bb4144107505b810208aa82cc3a3083d415e0ff8a0691eb194432488f481b3036407985ac98d712dc6358a9ca0ab12ec3058eaaa0a712ec77285a48ba30dac2e849fba03627ea357c9b71e1e1abc084505189aa2d521ffcee50b160ffa648c4b91d9239b4309860d1d551ff60578c908feb1ff4235845d0fe9180620786009e9f3d3c5cf45eb89a63c422f3c3010c8a17ac2f3504d8c6e41326ecc65b1bb1413e7ac853497c7025c5f142bd8a2a0af2826c5190b75412e18182a6a0932db40d95047888604bc0d950458cb615ca821c4bf1aba14d2820c5330a5616ea81fc155036603e4167503d9dca3422805c00f201505c60828170a0772e7c66c42bd857a089a45ac58b07650f8e0e183e2915f22d413d88ae836306940d880e6a073098c69e50378c6e0ae415050359f2a2d52818cd79034640c2819c0e301b606ca818cefb09462d52296c5270cb614b4306902f8b761912816c63705720a723b0c00f0ec128c652a8a3104ea26c27dac3111f693fc604e8ff0a057110c2e847cf884e1f3a0fccf9503f116e65e485b8a05340a453483df14dd40a61ee83e1152d409e1ee89e6a04b279c1f08c2e9fdf14242f3c5e709511d860048fee8c4b1894470447d88fa16f425445d1937617445484627894e08aa2cbc1c70b2e189c3b05009891e10e480450238882123c20a81b2a043162c2004b1f98da18cc7414b1981fe0eca58bcb1707ba0f7c58c4b17962e0f8458f501f87b6277a80ec3e107be2cda80dc3d707b20f4c59e501989ae0d0a2ddc5bf0b7612a22f2c5e5202f056c22b45138a26191280acb8f0f71404e1978014a023169c2d482e9093e388a807ceeb047d403628684a8a017004c09850098366110435c813101fe1002803c645059e16242e14fe79a2205fc0bc8fe685770aec0408e06a00b2f1c1534201840222fa801c60d0c261912800c7690c393ffe70c844297870d043378413178606ca7fec5ad1a7a021a321c6350c8615ca7fdc905059937b636c8dec9ff3186c31b84e117b50616493818480ef01dc0524f6989ba3da27fbc65b1eed3fd647d8589052e3d642544ff391f606cc0938b549fe307e4660812703653fbe0088e929fdb06a40d18188998b02cc182809d02a2264468a8cc51f7e2db420345db80f2176c66f4feb8082137c7204fe98f96186a2edc0790ed605f402385da9fcf04c40d94fe5897239e27f1c60f1dc92dc626384b116e13f860fd82129b9b0a2c6bd4d7f97362e726b4cf9503f535365cd8218986f03d400a45ff8bf217fc56e4b79896a373428f4a47821604143bc46e997b6185a266c5e51fad) (ReplayFast.packedGroup 6 0xd6c7bd4c178c6e18f423e4a5b831a305c6fd4a3b9476296a544c3db07862a22491c93704e6248a85ad0b504d20a1c78450b5859a421c0d482871ba1361e0108d86947728ec54b508994b228e65488273147118fe31b863d0c7e11f23fbc7f704d52cc61e28b309117135c254486b911621ac16b885c9a67422428f41c99a66072252fcba31f0117263288a5f0ca2172283cc3791f612ace5598c62953f2a7c01c8ade9233008c00e8918a00301240d98fb1017200527d2c65b200101f603e8fa49cf7003473d501f8d46337a4cdc0f51c5925364a6899a9a930e346a44f578ed22eea71cc40d1ead2c5e00880c101f12b6e1608e3885bb1f2416e885a93c32b7456d85f915ad0cf6096833c9217242c118890c867b02f419e49db962e276c80f89e09abf357c83c8e22a12b339c10b880684bb032412e4d499eea110c70c8391041e24946a4508d881642147d34d49968e3522844cba3064d41360d790889fff068c76b81869fb7178c17744e189c2179a7ddc10f02ee012400a45178a2e0214266847c9eeb083c749481f8b3e16842544815904220543de881f08be1d4a7b7c37501813c462a28cec9aa312f46a84e939d2634bc4034e9389f239261c68c9290331df440a88190dc2208a71cc5150bdd38267ca90a889b7137c26d4dd181f209aa68fc3f706cd3146269837e985f112410e4c25813e3f6a608ce550951136e70c833f1c92136c14f44cb89aa132a0f6c1ed00292f960598efa96a303f416649eb81f209b2427cd3f17923c8a187c84f061d116e478846708b50f065a883c107a63dba1e0cb51078227aa4c7c98f13d12cd6397887495a3129c84a48bd918622fc22e88bc958f0a3415b81b2936713f425449af935e26ca562c60f0c1240ba002c06301c20012559c60b1ca9295e0c0817b036519366ff9003183d137631e904c883f1274628438b84da0a1c7164373a16e26b207cc0f92119018626e90031cd9017e7d3854109c10016027800507161934013806114ae017c68f8ead1b8e374401e8ddd1c4a107c1b94a5780c20bfc3268027000a0e2c0318d1b1b8e374406e80e51822333c7d6811702f205445fb831d0c620aa47888dfd1bf61dbc17d8f7494a30a442d1406180c60e3c326802700c2371c08b40618c9a009c0028a5700c229441f4844317ca18f47494a518c9a009c030803d055600141c58a57149a3a4c31e8c4e8c9b018c1c7864c93cf30bc4f383df16691936326844515660aa43268063158a3dcc5284ac586d62b12559c00514ae13e41c58ab2958b0aac526464d80c60e3c7048ac500c600141c584430c9a0bfc7958f73158e29466e38a5709f2013c6a48a51184a127425285a504d62b42563cb9f025e2dd42c78ac68c9b38242218427158a295c03180e501ba001400d8de118da42bc7dd864c9c13018c1c78ac5192722845264ac5958a018c51b82a914ae13e40318005071634a4154801b15a20a2c590cc6f1cc92b462638560958b00141c58a5709f2018c1c78ac4958f1ffc84e4ac585522ace3e78a8d098f201c2748882873b12fc7ac86090a690c96820860900361912002cd1b000902364b3808d143d0016559802700c201046e3811700c6382464983e907ea37741dc8fad02c2030c52b84f9130a2b345618ac1158e2b442638b2100420c9404685770dd6001403783850e1a1a9c1ce8ac4992738245598063004e374452b84f915920e3c5288c929c132acc0138dc7022e3eb4030806301ca38e41f482ab218605e45fb831d0c62382271ccab31b8e3eb403180e5004e018415582ff171e05e4712831d0c6238e45134f5b8bc23f5c1b34f1593960f0c4e74dcb98ee1dba59cc36b088a289a559cab300c63a7c5598063071e0dac5134ab394ae13e40318b3915663d6c0148d1f07d6354c6e8803d083e0e3c46b8f15100d2ace8638dc71672018c55983e71b960e3c1c28367088604bc2e08d2917ca14948604dcb96722acc1f3830300c60e3c1c284430b8234a45f28baf09be14947ff90b51a112ace52b84f900c60e3c1c290cd15662de63e78a2695670c0c03180e501ba295c7f58dcb025e3cec55981b3056e2de2866c8a1160943265b085850fef03f407c87f704d12ce686390c91eb6018c59c8a1b0556289c71287cea1934324865c401179242ca864c4030606295c27c806301ca0374515838f088604bc0d990b308020e843ff8b78a18f0aa450d50c5938e2b4413a8abca1870bfc0e68f9a955337d455450bd8c2a3c5a608c2ff1f5a073485e8c10a12f197c84b50c18686137c2518d37217f0d5c0c8826c8a270a1c772450f8a1e144a85ec1791f3542ee2808a0ea037006c6368de092b7406c011802112b542e630a8cbea16f09dc51744f5827a070c27a50b5a00632fa859c43513593c0e63a8f0290fb10bc43e46d38da621a2817c303205d26a64d4816513e935e65ea8c150c412ce601481271af127de59c89f707c22d2a749cd1b1b8e3a4c6f049598042256261ec151187942ae0208bae90ef16d40908876976b18f431c859109cd0cde5da8336a0b3235c82c836a9d5f0f0c5a043cb9582271c1e58ac693af3abc4eb8ae507b62c0a4ebc3d507a22b9a1ecc9d716660f645874c498a76312284ac4a10a69399641a8e65100d40c65648acd0b8e2b4280ecc0d0485406e4c4801f1395370e01089669af3))) (q (q (ReplayFast.packedGroup 6 0x220c41a8c7310d131ae440886906d63a921a2c4d706891d4e45c875311a52a4e25287ff1a6d1f5654a855b15251f4e1c8901a8aeb417410c446d9cfa2b72234c5750fa5119e236846908ce1f522a4c54911210b167428044835b06b41628d5e97d731ac5f5446d913a11b43e8511586ae129c6fd511391822f4c46f51118c2e3f6e7ed861e9d0b1274742510f911e2f4c436462781020afc31389eaa21b18fc212510b998e0d5a884cc8d0c89334631a8cd088b311643e44a5d9a163b72480d0e11bfd0b7616e888488a311443068900947b28f452e510788be21fa1cec6370c5e0e72852ca27214a2a3254dd107153212cc54d5107895e12b454e4dd1945a12b451545e99a7e305411585e908a119d61c8867493b3374477d89d88ce319c451347a3838206fc3d14f23902611ac4074bbd851e2ef25e6cbcd051e3c8a868d0d104254416406880f08ba204a3b1c7631251440e44d88550e06194476f4f7f9efe287a880c0130746409287fc5b921662e246aa8fde8b7333dc2dc41478036051c74650fd8a5611f287dc01b1d1a0c1432250d180ae27ea7ecd0d11fb12bee57d8b0f08922c02445cf59111543e61ed83c31601439e03a80c08a9b16fc2a650a190da3a944474d3b9eb22d0a55ec1e9054d271e7ca81fa84e32af455f8271138d2d465ae8b5093932b4c4e483dd15ad033e0df80ce80db12c403646298c9218a2066c1c51a76033284bc65102452bfe08b8d5521cd0f2657f83c9161d415610289169cc71d9c7314f5186b6114a3f5c1ab0fd501b600e806c9a1f343c13b498f884e263a230c65d0c350eb6317846086a7026c1a9415782ae0eb2652c2e7194931062a58c4091eb120447a451185fe425a227c1a91ea108e628882388107020c22743a589760e927f8c1cb1fe12f0e0208bc2a00f0c048035023a0461112026c0090099331604b8cc49ffb016c7fe4fb38c22415223cc66308f112661c884988b0312ec2c047eb833e3eca036c4c900d9001e00c80068c5310bc31444618c72428222dc7eb08b6118252dcad114b543de5ae80d7031943d664c8ec71bfd43ce63b85e119ca381a683cd0709423082878c27716ca2d5a877c8430f2e094444f4b3d834e06bc59e472d8d9e1cb24aec99902d605a44ae4c1f8486403c0d48c1ea1db24c449b83db12512cd659a889aa1d720cc397883ea1d339b45688f5496a3021c58ac111021e00524ecc26b16a209a2303c607111d26664ec8b1502ce2662873c0f108494396826829ca1c7006c8078e8ca1c3143413f8c989c17006c11f8e8c9b0f143464c8efb1ba209fa07ec26b04d203f460c4c3f8cba30fa11cc2391df509ce1398a1894872fd415342779486295413b89b08c7f18c431f49519b0e32ba3b3c0211c1513ce4a884f30ecd2da66978951124929667f782cc8c47296431189ba810f053c0434b3386060a3c7ac43d987b22ccc58483df160507ce5b4862103e540d67a3867f2069437e5ad89ae9b57197459d43cd95fe274c1e68b0e967f27d45a483cd167d341e6d581531a0d43763fd82a6a1b703dc7ef4db79b6a12946db4f879f0e0a9a86cc3e91941174620185d093e7039407089f2a1af05fc0bc8b8ea1ab12343334e97801a3a5a679ccf314de12bc53550d3851e0ae432250d18602099a867c385083e19ba866c1cb1f3122a645486f904a2218a0aac30102a9431e10982aa9d430c4c3334db191ce35ea595c4431d7e2caa696c6bf1a591e6e1fc89a3076d0936126879a91cf2f5447340bb9d4202ec05f834091cf239c26f849d1b613eee31582a69db710e4678493982fa3eea167c07312710ade7f782b704ca0b3a6c0c4b9083e13c24eec6090c1e3aaa4d1c9dd080524462dd82651db6307a1a3c70b1bf60d1a11dcd811e1208ec488495392a603244d150c385fe0a8c5aa82128faf18943eb853f115d102620490b2a183311411e50b7837a122a412c8251042181c3de505f924e2d527d4c2a320bd08b668a822c95c72b8c57683c515cd39be72983c71cdd3e4e23e844087830f047298afd07862b92011c01d0046245a7bcca1d143209cc5174ec19d820aaa7b2c35b0c413bfe1458d809ce70d6c63b4979819225e2683cc211b5612947ea49fb9f7e0a444fd4c478816311a473cbd509be1d9c739823c8cf319e468348e39aba419c15348c58352068c0c34819923e084c40c43bb87762b8a3d8c8e30f62231437088e687ab0dac1ea42b7834e0adc15041c9923e072277ece7d16112fee5c48117024e03d415042c3851a0a3c16181ad036507ce5c281f317f6010c1bf4ef796c62f241fd4b439686191205cc0b91f253abe7ac8d2b0c8907c60c68b5f16ba044469b81f10b4535963188f7898830cec8424c178a760c225c4c00b1ac92d0e7ca8550967b021c5b64b239caa2e221eace7d15210f461ea83d114750f5659183d496772f6c30d458d99f22d942c68d12858706cc16189ea965f049c1504b2b9dee114a544cb2b15122cba598c2671e1209a407c837b050d2c9e2c58c20877b2c9c1de4b2f9dfe29ba595ca971dfa29a2593cc41164e0f6c5984b2798823abc59d43d194720f3c1e88a6e96472c8c1e783d1164d2c8e59583db16452c963188c168ff72e4446b43bf987e3ea21decf65077e2cf41de8b4287ab2ca459783d516491fce0a9845288c31fec23087f29ef7) (ReplayFast.packedGroup 6 0x14292882b1a7a214c073482b83a220ac18e863117ee001409182ff002203cc07880f5021e02cc15488d7087e0a8464290a49057048c0e88183000a039c5e380b1105620b408784411c4a235c85390a4905b00140e8818301ce149469e482b800a07440c180e7016202bc5e385250cab34f461b8b0e824714940e880050caa039c5e380af016230dc41580f715fe048a415c00503a234f4073412394ba120408181228cab195452e85250206074417f8183177e231c5bf80f701662bfc2408123872220b4091881c8cab2974292810303a20bfc1c888230caa048c40e882b13c6036c0968be316fd20ae4158005178d20ae52e8391104619540818123103a149441581131c1a2c3e07b8affa11e0aa2415c52503a20bfc41590f694bb0e3c410482d8ca2193c4164a3987d235524f1c0db0fd640ca429c2ff01c520ae002852503a20bfc0878d3d01c6039a292ca39072213e4292482587d20452292c82b104a28e417f80270056249c0e8878108fe2f1c1c7802b0552009c006800b0012045445089e30a4a17d422190d90686214c25190be94730bfc013802b124e07445e3800907220a8c0268a39083e3ca48614a39978e0bfc1c88cbf0cbe182c6b48fb30425209601382ff0722209402690b9208520961c8851b10560bfc013802b124e07445e382a9147239b42eb838f2152247c4124a39804e00ac5e382ff124e07443c0847f001a0e4465f865f05d218341c58e091ae520ae0138bf5022220ac4ffc2ff0b4e0132415c111004e2fd41c783910b4e0dac27c8445214a131c4158b4a93ef093c5e88f6c8e2f09dc5ab8d431c19191e1c78005041608344fb84431c32109c072804f0e2e2f6432389fe9097212c656882e8e2f0e448818a1b003631bc38a86551dbe1c5a508c3bd10f527de1c78005041a324a4abc01b144d18663e5861891ab3cdc71e48cd98be213e63b82f28fcf0b9c42747e180c63a4a1b6c4d306d91efe322828f1e11176e11a85da8f770cec21147778fce1ddc3f086e10fb507d614981f48ef3100c0c685eb0f7627dc4ab877900aa1efa3d3c8d51172233437087a693c7429440349d9968e131c450895693532d1c2638946933f19742998b3a92c7123c7df9008909b213444d48f38826110a449c2932211214e5c28d2c909b3a9443a484595fe10f241ccf3114b91ff64798b34820f0e8c44e404d820e0e442b18385071e013407189270f021ff42338e351aa215ec6a1836b088a0b4475882a7214233dc61083bc8ffb0e3c75881b481c700ac05080e28fa30b4463544678f02249c0e587fd12d5041e23381068beb0fcc1b34107871e084c083844506d62d6c51c8c6a820f17d41c28213071e01341538b5b20ea079c08386c28f9b0a8c10987c783b2437a2fac0a1009a00ac071c0db01c62dfa28ac5150451041e4b580af1629018632282931ad101360308107009a06141c88f370ac60e3c0da81d105460c745e3862f0be906d645086c2809b0184083838f041206d402645f593b226ba026c363013e01341b5862288d30e4408284688bd717ac4b189a88bd7278c4cf81671651041e083846785460e3c85743a38fa20674429435586d60d542338e0f13e90d56449884d033a1f320dac445013e1f1a083c06107223244168806104120e442fa89270f020e3c2f581b510720d542018e892142334c00d8c6f0e2a195475d810686ab01842fa89270f0217ac41c8031036a0e3c168820907460d9c1aa8ebb142120e60da838f05a20d6475d8b0e8bd701842fa838f0f02249c10483911d423aec80d41b5884e0e3c1c8836b11ae100c2f584bd09e1041e1c8883908d2041c0da871487470e3c222844308020e8c2058844961f317c50845f58bea027c03082090722158c79b8c2d1c4231bc70a8b0e984b184c30690fc9423284444091070f9128464408c4310d1113e4bb816713810186508885f089e0184153839103a232fc1b28e6d178e3092508c9af00c33d2c22783910426249c75d838500c20a8c149828b05ea400c6468edc80c33d2c22782130722249c7be82a703a2309450880609efb015c8028f4b86ca113a733c28b0fed309682f821291e723cc7be887291e7195c4794627851a189c0d94857887222aa39dc6bf2055113e1098e6710ae0a8c0e88213018630944938b4f178e039c227873b1dfe3d2c18990348e771cec8594c2590ae0a8c6128bf7215d309642b82a303a2084c0618313184a0d8c81a9116984b215c10981e306c6036c0e8911901f2309288cc0c3222d101e2dc8406a22f04248598f0f003a1cea4dbc9e7080215223f1c42f0fc5215e1c789b705a2084c5ad88572165437e4248ed9110126de86f821290af3a242b0855b10ad1cee0848561136e1cec42b485998be39b47ea47c786c6013607180db0806100407f804c85bf0b6416f885888d311a43e3507d93d60a8282ec885109209ec42d404d81b6026400a804d146d20e61c888389df31f240ce88489bbf103c10f4b0f854e2c3c0d3907c961f40cc1468127012e3b722ffc40f163117f62fe85ff162517ee58685fb161d2b6e2c48adb0c891f9677c87e498270b2c31b8dde86130c246094b7788922dda436d03706cd20e600d886d112231bc1278838a06f2ee47eb8616a0370a9c17782f5206e185a744c39111363a2443a46198c6618e430c4c738f92)) (q (ReplayFast.packedGroup 6 0xbb40bc8c150ed6388461686170c7638b41c7838d070240dc5cd800f00fe40241a082810eda091414d8e8d055607f446584710e361c7c35686f1153e1a744c5803912f5232e0b08ae7161a2ad46fa868a8edb185c31d8a510eda232a469cacf130a2aa456048cb8c2e13143748bfd03d23a344d4476d89f2051c50d476b86b607c23b3c35b0c3d0d7e1af873b8306187a2cec2110009106e50f89671b863b321dfd09f16bd0b1626d8b7483e338a43f8848f058a106c0c5814d03e219743f883e916d60efa0f8c7f11c520b1420d859d1e7e123c0c585330356197439d887b07ea36ac367899b03e2290c687473b8fe238a4162841b0b3a14cc2958361091e062c0d5838d0cba0584544873b00361f2c5118967143e3dfc0378e6288370e3c1c682ed1c520b1479f87f10be2106c305860d0bbe17741b385f5184e2dbc5c48a9b045638c45118a29145a28945bb8a0e883719741c7838d05da1dac0bc8e29058a3cfc3f8816108360d8430a852b0a66232c3b3801b0dda43ec871902f0eda078c76b90088ecf288c4b38a2f1452287c0378767195d232e7468c9912ce28bc5148a1f12a2283a3b5c3051d1a23e2162c38f07021fc40c183650136334430f8cb716d6232c1fa802b16da1094162876a9197060c1b287f11d96187a3f2c779100d1f8643c88690f120c34441476d8c6e18f420d852b0a663e4a20dc41b0c2d08e668182390c891b8643c88690f121b84441413182621db23d8cce106511de60fe80051a5d1cee1fa86091f25167630f841b9be20d9a1e8c3d11f11105e6b383d19966148a1aac663189901a625084bf098214bc03480f108360d542ce835b1c4a0e4c2a7862107a2100c4d183f90ef231e439d879b082e2f541108b368ef32f5477a8e068e7702fc2a78e251346090c6da88a121110f461aa835b01e214bc260841b0b3a38941c98621017e14cc182806906ca12fc25c84a1093a2844759873b1d6e31e40d988ab10f60c441e8473b85e61de415181150e751de61b5811500c61de22cec0f100d214bc718853305ea2b721aac3550a5e01a42ce473b9c4a100c1b585eb0fc90d5629984c101e2106c034852f097e12e424e8e250e760a8c1aa870b19fa3f8239dc0630abe275c39d870b03ee2c3a39dc40310f5167628d85330da631ca20dc0f10a5e167418f841b0c0f3a3450d441b8b3a0c7c20d84bf097201a4250853305ea43c45ab827703c203d47d682148b3b106c03480f10a5e130425f84b90a66167410888c7007e33f41aac40306a9167625c84bf0982231c108803f0a36397c67e8403143643bc3e4859d0c0d106e07887e087ab361c0b6c62721c103c603484c1097e12e407882ff03a238940b688c701ba27b47b9840307a905b607884a1097212fc260852f00d20bfc0e88e2502da0a8c26388a1151905b6154804d01ba27b43fb85d081e303c4825816d01e212fc046416d81e201a426084bf01c2039406e800511f627b41038403054e02542b382f505de184c56384910e7503c603484c1097e12e446380e501ba23ec4f68403119501a60b6806906ca12e425f84c10a5e14cc1ad80f111f60e3c33383850396128446380dd034a00140c3818b0366016c1088d1105e23e6c08b8ffd18ee08841fc82bd0f36106c69d40f182da14cc1ad836500d2072c26084bf094223ec04680dd034a06cc0c3818b01e223bc17883f918ee0edc09782a6811b0134155406986ca389417f816d0396058425c8ca50c6a061c0c582ed06b61ec406e8b8f004e001468880151ffa045c0338c990772324c06184c11c0601a404647b185fe119c46389ff0ca918d649381a5998600120b6c52f098212fc250836506b61ec44ec816d05fe07347128393034a069c0a9814d13c633f447a80410f3631d41bf41a5971e234a0b6c3650f622764299863503560694180816c93b306a40d1803b11a733f40c3463595fe0a9c57f87b1000a14bc26084bf040e12841b28635072633a474689d717363a5c1ad85330cce234c0d089d911da09b463b8b35215601048698cfd03192cd667b879b0ea5276631e8d7506fd234e00282071f36069c3e18d7516f118d60e78c5d05560a9c31886351d2e2e6c1038f9b034e06a43e147b193b214bc2608aff06b614cc25f84b90942127428d8b350426234c1c98c5d0c5e2d6c1538c7f00ae3cec746879b075e275c73a8e7d15f61ec2469c38111a638c473a8a1c91a70bc463b8e3113ae1d4c20189a307f204443cd817f01722d2c68a84190c411d4e3a9888d911a234a5a5c151042623ec5aa82911a2a289c1bc87ce966b27641558afe95bb14cc25c8e75097e2b7456c85c715a92ca61098b0f923e201a4ecc52f15fe12e47128eb113b12bfe25c88c71926073c62e83650c6218d41c08bb31d2e2e6c7cd81a70846297643e8a4c93c7100c1da8a1091eb009c74d48cb812a2932161c2c30fed231e10c8e928acf06342f587c88a4f196c25d86090a4e159c7f18c1090a72f2469f8cfe905b0e34221482b995213e23e1cd1520f9066e3308c5c826706640cb819b026513d60e0842f0b6636a2243c0051d25041e02788a110560a8c4508107072223d40e184f5090e0414393825b0f8520ae103801b18de013c1c88715119611a427a46558a4a0014415882d015e02c40598654905b074417f80e7012e05dc824482b83a2) (ReplayFast.packedGroup 6 0x12fc6ff84bf0a1a0c6c40f84a91ada3f8c1c7801b16710c6e25f84a50c1e18247ca89510636191c275850d1ada3bec2ce80e507a90c6e40a8d810635205618d8d6d0e350c6e18d84eb097e37fc65f87df89d612fc15382ab00ae1f7c480431b86ca13ac25f8dff0c1e0c6c1c78927070a0d6c6a188591346006c646821719ce20524d1c60f0c1235b425f850d1fc611f421684430de12546059901c91f335a42ce48f58a662f6c23e45518a0e1542477c4df0b39239e7d182169197084c40348c99a4e2cfa44cc6471e35225e65f87d28ff30e0c049466d806e19b46ad47f58cc23dda3f8c8fb0c1a408469042ff85de0bcc17f90028fd718fc22147e1a0e213323e0cb9f1fea38623d8c3f5088a045401c85a68bfb110c5b6910c8bf71fd43fc433d867a00ac009811301360cf647d8b9907ea109c66f8e1b02ee05f458a83650c3e3efc19e838d087212342fe84f90bf634c46738a148bfb337c47d8b1502ee05f47df8b99041e00ac19e8cdf071a23ec58a83f506ca386c30f8939173217f40a78ed71d1a1db61e188848bfb0cf470d8bf6867b23ec66f8b1502ee05f47df802b1272386c5cc833d1a92436465482a6867b337c58a88fb02ee05f47df8b99067917ee70d8cdf18960aaa19ec443067a0e4a03ac8fb034606bc03a80bd162a407a1e7c5b718a213c21e1c9e10bfa17ea1ddc3c307762b921e1c3c3079e2bf228cc35d0a311dae1f984448ecf23ec84e474187e6045238fc899112e227238ec7b9007e167238dc4bf0a4e27722c6c7cb0976160c48e43d78b1a0f741eb8b028b1b27441e789d2858f05442c682c68de3085474946c98a1a01f4115469d809a0862241c48308050c6e0e8831a8b1303fc7e542c38b120b0a1eac3d51bfd1a2e73082768c87402c03e462b8b7e0aa20fac6370c623e540fa45ff8c620a3c7ec45d79142159a2d7cb250839161e3bc84d5124913d682684dd053d07fe0ff86c8894f134c794447187d23082237c02f07e6332a223c4b51a6510fe103800487931c2c01d80090fd605f45c743b7830241e452b43af88fa0d121d5c65f0cb61bb21d3c76f16ea0eaa1b9c37314390bb60d8866305fe0e4400d8005207a2d1c7898936836339b41768365000a06c449383a7075e0edc5e38df2876f37840e88286875f006c3e98c6d03a242a21d3c01b16410bb62eb82a1800a2d1c2638932850f14346868ef2843f063c32240d184b2034475e414d855605320f8c137086e1b420d5c391035506b61b588c8835730c40318d48829b235c21f8a4c80730e3401c41179d1a42ca01cc381022e0d8c0a681ab1c42045c32e81f105d600e43f8848f030e38bc0d486170bbe06b4176838f04820d7c85941ab822e07c43f8814d0072123c32e83f10c16130c1b183590666061c7238e29001200340d590191e9a1104437910c83e300e41b1818c835b00e43f8848f1c460a1a0c4c8fb0c16331c5a14117822e19740a6861d0bba00e43f8848f031206a465b8cd11ece087c3e1818d1cd2054471781ad17ea0a9c0f8421f80721fc42478189031a028c660803f09be06a410f8bf5029d087e3f8814d0072123c0c4818d1cd232dc32e8c1d035a05440d48e2f03e309047d78270829f0a9c3b982aa822f0bb4168814d00721fc4213848f0cba0e3c7188117030e0d9c0d5814f02a60d5c81b850f198e164c2d78c3b10d207c427a88d883e3195c6d78dd4822f1fc40bd88fb03e20e3c04d80a3022e0bb4175814d091e197415382ab024e0e9c10f8e21185a185c6af82a0874f07844fd42a1854208fc1d680111e01087e7d990d0822f0e3c01c87f1091e087c0c38153029e0bb40a6865d02c238c41b3811706ae40dc24f84a70b520ee4469421f871e0bb404482d10fc107c624780e12029053647d838d03e20bb41ad8e290fe2123c32e814d0036400c1d3858b081a0edc10f83af1c62036c67d43a783e2006c1b0838d0c2a0bb417580390fe2123c20089e7136e1e347a98c6d16e60a1e74c8186829b07c447d838d0c1a0e043f8848f0cba053426b87c11f62104415d88e71d5d053601c836111f60e340f886150c1a0bb41c0835b1c521fc4247865d06ca14ac29981871c8e05341e48edb08024084143858f0b0e111c1d3829c888f0a9c86243d192b20ca21e4c44108fa18fc21283b511560a1c31582a713b621ea0f8c03906ca063201cc1f106b600e2122c5ff036500e60f88359071e07c401c81178cba020c5eb82eb1829020e1c08dea8073020c08b847b17ea00e40f8865d00360d7c5ea8241048a01fc885861686bf0e34746424597aa090403f8fd6822f00e432e811716d6309c2ee8616822f006c07b8bf5007207c432e87f10bc2362430b840d1c723e4432190fa810700e4081865d090217c40b0824501062dac07b8583088e2f5c2d481170956005c1af8a1f064e1c74237408383e20d740f887f1091e19741e4818b0c3a0e0404143c9848a00e408184810be20f247bf838d1d010f260b0835f143e370c3d883c314490d7e0b08ae7161a2ad41e8868a848b00e4081865d090217c430f8617030617842ee8c27048a0a6e57190f9079109160b088cb08e21c7c3788741048a0a6c5768aeb1b422ab214dcc05195e2c4a122c997131212dc191403983e2040c3f8848f0cba12042f88161077230ec088810f07e60fd41af8db30ece))))) (q (q (q (ReplayFast.packedGroup 6 0x17fa2dec5bd0f7518ee0e187a2875b18ec1d640f1872203c2052c02b014a05f447d8fb88d931fb447142b789420ada34dc42721b9193618189fa8c8707f45b446019f5208622a4c02b127113ae71c88b48983184455944838602421a192c60f0649101e3048f5a8763003c7e4431b884e416211dcd83047508de47d8d6e846b12fc5624229832a0e4476841c99c6e196c30b859f1e6903ce113822b170201f205dc0bb0a6603cc21c81c906c2123c114801b0e5a1a6c207829b10f508a60e4835b21e603cc247838106c210e40b6865d0a6635b4078850d08fa309447a84070bc62fdc1d882271c620a6c0f2881a839335b428685330c7e1974304864509d603cc21c816d00722fdc2d4801b09d6161408a87df04e102ee29980f30176072460682290b3e1102114c0bb0392153c11b863902da1974078851b0c360b4418d8818839302ec00d863902da197429980f301e2143428d8d0d04520e0464681c921ea186c1688818839300e407884eb17161b5c3a3891f0f7902ee32e853301e635b428680bb045232642f1902f091e190a05dc53301e635b4241848f017608d40e485e317b6381c0f7864283930d8432e853301e635b4286861b0c8a40bc74c8963204502ee24180bb02da1974299850d1dd63fe417485e3205e0722241c16d0a6635b428684eb158a3f8c5fb82a7085a4252203c65d0a6635b4286847d11ea42142f18413091e1b221e0c85717d10ec66b6850d191a162c2548f950bc61b244388dde863703cc2478d6d0cba143430d816d0a6603c417490f51c0e190c360902f003626a2182c7510f4d072615380f104321bb450d416d8e2235b432e81f91fca3b2472a85e3201d03ce6b6816d034603cc299865d039207e47f28ceb1d5508b62998eaa83f335b464c85e31caa3b220e4c0f306b643cc1c083610cba14cc0b681cf034238940e481f884432c0c57a83c11b4a2bf20fccd6d01e214341148c991d1a003c0098f310bc6406478188fd076207b61e0887a83933b04463416d8d6e03ce0348dfe81e30e3c07980f11925041e00d8ac881e303c46ff810701e60c6c0e48cbf000a081c3968c6f02d907266b6850d1d3218343098005087e016c02c838506c2039484e90190392101c153877b17ea381c77584830c86006c87f41c9a05e1f3c4ab40f181e603c2083c0f30a1a2f9408381ed1d3235b418d81f90342072c51982ef0a66183430982b5039208a47d588390016003c009838506c2120c80c8f0307620ef42a490b28393041c2868be503da07e40d08a330a66072c17781c9044208dc11141c981e614345f281ed063635b40e441ed83a207e2083c107197e08b42868be503da35b4079831b03930a1c0e48e92850f0134152422d8a1a08a40098be503da03cc08390e1197e09ac1538563118d07b60838cbf0a6603cc18d850d03f2067c0e581ed06c21cb4110822900163cc4241836b0acd0886079824303c20aac74941eda08214cc6b6831b1a1a2dcc03c809f0d9e193413181ec83f30d94073410781e603c46ff40fb8f9e0a9a079c38f03f203ec07981070166006c1218365178e1e042998385098237ca0fcc50d0636041c18280f301f638f434e81b081f703cc08380050166006c12181e10f8d03ce11080f3087e286a079c22101ca001402c836101f6041c059830503f20c6c6378e410c7a18e4299895101e608b470386c90d82004c300864284430a1c11044c18a1a079426f8f55088a110c1d0910c850f0724083422181f60d941108107046e2f1c182831b0a1a3f9429987eb2006201c3bc8dcf1ef108b617786ce8443041c6378cb5161d0726182831b009a205207dca2906b6143407d8c7720b63afc7a840fb83f21192079c0e501660c1411089050b5a1f6484e80fb01e61b7a083c1f90a1a08b464c8f9718ee0e3c26081c90dba11940838a2883931434114800f1cda38f46b6831b050e1a740e881f7039113062868229001e08b47368f971bfe13041c78c9918ee02040098ad11c7a07e418d8f310e2e1d9c2ce81fb025e33c421e47178a1a08a4040800b050e074417a8716902b086425c84ab9cfe0862116c50d1ada08a464c800f0bc608b4323838f088612ac40a86131b262e7c47c4815895608b4299850d0452346c3238c990026003c870859d0e6f2d6425481e904d512ae116838f088614341148d1b063632647638207095605b632382a701ca05b2255cd931f3d106e4ae8999133a05944ef422d863607e464c8ec7045a109c361422d83a60a1a0b6c50d1932438477d830302da2c1c2ce41f9845a07e460d8c9883f307e4059822d1ada00e40e5850d08363a648234415825e110a0fcc22d17ea35b418d84150836183430982eb054a381c00781f91bde286a20dc0b3045a072c18d850d1a3a1b3c5b98cc50485105620a81cb16e6331417586cf18dd10565fa80b31ada072c2868d971a3a0694323805903663aec7f3841520060a9c11b859c845b1434116841b1d3202cc050896b01660c140508ebb1a22072c5c78ccf0e6e08841c782f10d8242ba20dc1cb0a1a028468e422d8a1a30f46868d41045a0ee46868161018637fc6858c990956130403382e71da2106a116c38f04590f561628440845b2054286843d045a0f5240ac00b1a1508b60e5800f016204b411643d5998234340e5850d1ada3bec06b8eba8637) (q (ReplayFast.packedGroup 6 0xf1c1ef8b00904f031429984c30c3e197430b88178bc600e4177477f904e20a440b830d0efd042e08589c288c7118c56b48fb8b26187a143c8fb050d069e47d81a681e723ec079422d91f608b2192c8fb064905a647d81688b1323ec2c4469d91f61a72046c8fb01191c6e47d871a93c723ec86b43b791f60eda03ec8fb00f9087e47d821e875f23ec1d747c391f61f0a293c8fb0a4d16be47d85ae877f23ec1df49e191f63092026c8fb00991efe47d87be868b23ec1a2462791f6189a161c8fb0585277e47d8ac6912723ec449406191f60182233c8fb08cd277647d8ada8aeb23ec2ba49db91f6434a445c8fb111514b647d852c93b323ec591454991f615224ebc8fb164d274e47d8b42936f23ec85a49b391f62cc2275c8fb09d5266e47d899a935723ec84c44c191f613024cec8fb2001145e47d8516916b23ec45a495791f627aa07cc8fb01f123e647d904e873b23ec1ce48f191f62c62475c8fb14ad143e47d850e8a2723ec28948e991f642c2472c8fb200511f647d847c91b723ec7d943ff91f60ffa465c8fb2041228e47d905290db23ec81e485d91f64142425c8fb1fe120de47d90328fe323ec64847df91f63efa3dec8fb1785168e47d85a28efb23ec4f6458191f616023a5c8fb1f61012647d804889af23ec26b474191f6236a363c8fb1e011ae647d8f588b5723ec2d546a391f61ae206bc8fb01ad089647d82248d2b23ec716464591f63aaa2c8c8fb0d45162e47d858a8ac323ec772450791f62d5223fc8fb08fd11d647d8e5488b723ec68840ff91f603fa1c5c8fb171d0bfe47d8b7e84fb23ec32241b391f606ca122c8fb0489099e47d8bbb0e96207a0dec45b11d623c4474846b11c905ce23581bd19362f840b940c5818a0c7a0eac3dd12ad055e0098cc70b52055c1ab416387e2325a09ec8fb0716004c58b40c591f62fdc17481d507021adc01c838d071e199406284f91e6e32441048fb3054638846168f0901e608fc09e864311f63ecc859413d87122dbc3ef40c597ee07541c086b700720e341c78665027a1584062863900363884299816304ce257400d90b319c6232a133c8fb0a0e006c31c863d168630342c888252165058e174816304ce0a8c4ce416391f61dbc00880f5203210041d38440818b23ec2b0813d17ee0ba41c08039071e199406287bf1c5a18340098e7b10d9031647d856117ee0ba416881d50d6e109c1c0838f00720e3413e83650a5614cc17f8c250b761a540818ce30552084c0ec87c902c611d43c4885b1a4a03120b1ca2912ce21240b182888d2b1994174844111f600e481087f113321f24082877c8c8720d43c48251110509f6332838117ee04f42b0838f185a0ba401c827d07121f7a13ec13d0cca185c2ee86dd0ac2075435b8039071e09f473d8edb076a279c43d427d827a199430b85dd0dba15845fb82e903aa1adc1c08039071a0e3c1b3903700263b6c34a827c8ac304f45fb82e903aa1adc1c0838f00720e3433283610e82185c36e8e210bba177c363832d0f7a1f242b08643020a270a3dec8fb05d23a3c70982c3002600444cc80c08d8f185c2ee8c2d0e820ba413e84410d2a3a3c7a3876f051a00340098e8b106d1a563e485610c87131c15190b310a2156c42a886502921e5213ece0f138504f647d8bf703aa1adc01c86650c161ec409e83f10986087c0fac01b134104f647d8bf70c1618542c982e905a2075435b8427070200e41c6838f0cca228c77286450c861a5421c81f50546170c7ca82130dae013c5ce836706921f24082827d027907d60fa895d03711a5632181d50d6e1ec401c838d071e383c3be427d8d261a5438286c7109609f43c2886518ca21723bec8350f12220c12889ac8c8723ec3328bf70c16228c3228ee50c2a075435b87b100720e34321823f1f2a0a4c2e18f611c1e23e4441464391f62fdc332860b114619140ea86b71dca18542c982e900720e341c78c1506ce40447288e2308722e7425186430b86015c0dcc7bd0efa208c40e8bdd0372363a451c1d511461ada4d1ce2317dd268670789ac91471ec401c88a2933b00144d448a380361f2408289ac906f23ec4518425036620dc1a148a3835e228a4cccef1203910b647d842c8d9b303463640d981b2001213cc8d72121098608282611daa098416c86cd0d8e09e24b1c2d90f6d247e7da8cbe847323ec3318545170e3d1405b823885c711ac171464383fa127c3218f3919de3da448f47e986ba1fa24aec1fd000a247a0ffc03503fd255e1ed89c29273006c7188c6d045123e64e089ad0ab626fa47ac219042618046e68edc91c70d641bf441782ce105a464c20d20f505960b287c8912f195c84d48718536443a42bc64700b920e600d8f2e82d70fac6d6416582ca27944b2816b13f105a62b8856b20a5059641c816902ca26aa41cc9a102ce2cb240dc9b31b4520664648d2707be0f1c5a0481593d23edc4c783dd169112c62588cd6836303c41c8889703611f7e1798f3105fe21b23ecc3911102220c624883484a7094c40347bb927a2b045618acd1e323972192c4a917b63d6430e41a7834e06840d780f9051a3064133430386060c9206cc8fb01b101d605a807481c723ec07143c991f60f223d1c4b517590c06180903e8ea3069c5494717801a4402388c56d1f491b7e47d8c228dbb19745dc45ff8c7a) (ReplayFast.packedGroup 6 0x62c1b38485099a002400780490fbe053c51c8b2f017a11ec88a44cd8316021c30f873b090a0d9c5fa82a702f205fc12d803906da124e7698a3f036601fc7b7436d86da428a242c9e319f904ae01e8cfc810f096c2668209040e04ac2498111090a2fd45ad82a71da6438414881e70b462c540be8086899b04ac6b286cf0926044429883610316121412d8bf50072090c74682a7099a084c20e85630ee6436467b8b150f36178467244cd97363c740938c4f21b2289a095c5310316121412d8bf502fe05e40d984cd02560a9a266ccfd099a1fc410944cd85220a9a249c5310316121412d8bf5007211141b582a7028e289a242c36103162fd42988e310a6614c40c58bf500720d945ae82d10c26376c7e380bd06f62c544f088a113ae21c220ec53109a63b2220bcb47124110465a3893c8733178c4cd434d97ea0aaa12ed0b30516286a12dc25b03162fd4129425b97ea0aac50d418b8142062a0e5ce6f1e2a394a0c5c18b05a2096c0e58bf5007209744b58927016602c40578187162a0d846668d51005e30b41b5869d0cea41dc4ae90a5170a211212ec0dd000a016402d825b06c2062c0e58bf5007206947cc85a304ba3ab422d811d185a38846ee83850732081c676834c8733001402c86470b3a137c20e86a311ae397c1148a26869b08a41cc418b8396062a12dc1cb04b6062e5ae818b034a25aa12dc34d05d60e445fa803904b60d9c60a893884b7006c168839101e231b4450825b0e290d365fa8039069a25ac05a80b316ba104428d88a10fb11046168839106ce0d2420b88a10821105e41f889b10e6221c0e086db18e110465e98868869b0d340e5800500b2422c0bc80dd00722fd40d9811d07330b44081839111421ff21a6c6351d750976666818684b73a94434413b931e27a440a81d513e904863288437038604842da825d04b61c9c1a6879717ea1f24082813b1b8a1a4c2c986cb1d8e3a5476a434d890a0a045a6845d0f921e443f3827b0f09096e32884370386096a12ec7870ca210dc0e1825b0e4e1962118c8810f9211ac442421d99123dac3694007899a09740038a690a36133412e800709fe15ac2b8855307063794202840b14ca112410e83990e7a147c2908beb0be2228a10ec9b90f622a22003c4d30ad615c428d8553097a2dbc1b187f9070615ec6f284df1dda00240078405081610440b1833304fa179c37483b9193a001c20b821d092601bc27f86910d061a245be86f70e8a0d343ac8da10e722bec1188aa68eb31d6455d46918d223ccc55846918032359c7998167139d08762a9821d134e25f44c689810bf208c4453421d88920e6439e8f81132e25fc4c182310439105e20b890f121a242c6178912882f124c4aa891b127612cc2fc801f082d124e27f844909260e645d04007881624c45098a851452281c4de897301da001a28ac4bb0ac212a21dbc17b076d0976266825d06c6298a12ec56b0ae2146c1c1857b001213341b384bd02c62f3c0fe84d31bca104413e8bdb0af6003c77684df0cde14542a9892b15063ad44d28af7154a097455c44cd89a615ac2b8835906da261c1b88691001e3794208827d0ec61334277880694a30f9c2d34a43a07636c208cc1cf0231027607b802b023205dc0be809d1a7a04b40d94a3387ce358a4fcc38d08891c6e38d8d8093e312fc307852b09ae12a24d4ccfd0431224e26f8b7490bb104413e4827897615c423a84f688ef054c7c1447388ee11cc440838110f120361c5805c900b191c6cb885c90070f3c6ed41399d7a04e471341c5838a3a1a27ac6610ae5118e024857a810f0d6c043441b888a274216ace7d1385088e1c88647009a13e20fac4f912b905ae0f481e717b60182016c38d13f2209c1c78039018a197401681f509220e041b183610342068c16a860b02d60a9c5c8822313d60f32111c2a717220bbc44982231d1a0f3643e8a2685ab333430e8e690bbe178c5ed82d50456089c00982a70d2a07bc69b42d593d63f320fac9f902c600241f8802d0882209c062865d1d0a063c0b582a717b609f45d78b74805b0d8c4fc8ccd005a182c41380390cba0b541f881f5043d0f1e37689a885ab00b416a83c713f233341c780c50cba12440d189eb180d0f1e4fc8615104e0e3c01c80c50cba354c014805d1d2e124401f8359033e3b7427a8b6085ab0e3c16a8029070201740318093007e084216ac9f9005a182c413865d05aa0fc410f802d05aa0f1c4fc838f00361f2c10a89a8878f27e41e38c8b0016058a1e3c65d13f2182c1f88827043d0b564fc860b104e19747498645043100b64fc80390cba00b41b0861d0bbe178c7118ccd04e3106c3e4402d8cba00b41b0861c805b00b44fc8827071e00e406286390bc617845ed823f1d1a1f2413880051d26161c1f888091006201440682d508c509c6108820f0702024a016c9f900721974016861d1f2a14ac216881f0ac2161408a801b04e100b6413838f018a2f6c26a83c7005e00a401682190dda3f321e3c827071e2f6c26a83c71c3a231a1e3c16313f10f161e683c7139e0f144e149eb80360904746481993d620644f889c2942b40bc7ec4a1183ca26624ffc21913f73a7410849f986c2205a4f7c617018a3f6a40bc65d0c2e031440b861e93db431c14f49eb90322cfc4e183c513dd279603e8d02905300e408a43c7879a))) (q (q (ReplayFast.packedGroup 6 0x9b400681630b0a06e4134818905d6184430587bf052a0a5c1db418983ee062214ac1f709861844305864483ef16140dc84c30c22182c48e82eb04d216fc14b891d0f7e09b42b984f71d2e083a0dcc2e905a200b407441898b0a130c273802d0725024602483d91cf60ad40c481f70c220e0c2c2826b01220ba43ff8d61037231341c68295075d07de308860b0b0a16840e484750fd106e60c483d9056a280c30880490706161473d826b01220ba43ff82d11ac23ddc4ae838d082210c483b418980920f6473d809105d20ad40dc8b53075211cc25d818917aa31e474688ab039607dc456895d101107de02483d91cf60ad40c48bd508e612ec24e858504d60244145829503ee08645ce86e30b21062623984bb075201241ec8e7b03722d4c2c2826b05d20ad404486110c160b4423d828b052e062466d90fb076610140028e931a5e1dfc0e58c470f750ece1d981cb0ef21dfa23dc4bb1cf62d4c2c2826b05d20ad4044861105a2257423d82eb047e276c2e08e8d04220ecc0e5877e88f712ec73d863d0e0e430411e8025035e27b2239c1b90d1d0ea61d481b986c60e240dc44218c22182c7ca82970a1e207a0dcc5a10b0a01241ec8e7b04d6024415a835d18ee137417584e703720e4a208c211051a0eba0dcc5850b42139c6a3826b0ffe184430585930c8a2ebc3dc8d2911fa123c3638295147e0a3467381b887b316140248e7b04d90f2e7ca81f6875f075c363415780260d5c24f8156869b139c1a8902e8317109c3fd41818016328a024cbf500920604155834d03160ebc3768ff7035712ec0d543af97ea06041558005031610421d4c4c3119d0d360c08049069a0ea43f2434d83020d321d4c6090c1e149c4ec41dd885a08420c0c1dd06ca06020eec18b0092060430a8b5d075e0ea45fa81dc878b084410c803f138d07760ee853113d6286a1d7c049030218541d48cbd0c12183c5fa803904fa006c1d7859f1e4a0dac22280be875f01240c086090c1e09f435c8615031a0ea465e8dfd16be12fc5fa84a91c8a13641088d37054d0ea602481810c2a063425f86090c1e062c28683a90b0a2d8c8068235099e13642a686d70cf50ea60c0850d00921854304860f1322438411583a904fa351c5c443a98a1a12fc31e857f142240321cad061054d0dee239873086a711cc316430f88e61aaa175c6110c1609f20c0c18100f6062c5fa80390c760bac434830f0dca1cac32c888085d700e4450418197ea01ec0c58e3080f701ec822871105a22fd401c80e99142424205fcb0310c22b5203dc07b031600e405f856b072502fe024807b09763c8203dc049017e152c2a3881f00f603a45c4818108f6333435240e980f602fc07481818092160c273854f025a26441ca84c306a63254352412d9c7e1dba074c18b17ea03a40c08b5b043204b45cd8c8a830302fc074807b0a8e153c109812d1b260632096c0490b0a062c65e8e9704d903a6024807b031602fc2a58547103e153c5fa803902c226441ca8181003604b4074418193fe04b600d82ea80f702fc1d784a1075239a40c0817b0092152c2a3881f0a9e2fd41bd88eb0c8203fc4788e29025e04b403d82a70ae90ea6024854b0a8e207c00d8bf500720ea21d7c0490a96151c40f8bf500720ebc27343b78b3a1bc21d7c58300360ea650d82eb854e11145c8825b91ae289a074c3cb11a502fe024818b01d216840e480be81d32fd401c87d11cd102f61c587b8810f41b450f4049810e062c5fa80bd1d1a012450d40bf80720e4a051c56d1ead021e043818b0072153c2a28392810f096c05f80a3010e02fc29880a2817f012412d8cdd03c230b46b282eb201d028e024825b031600e405f82eb01d2028c79b839317aa33a44d184bd1cf1028e1c98bd51af230541d48ce919b20d9c0f283b71ca2028c5b643a9993e0862074c0bf05d6096c0c580390c26183480781e30a6614ac1d78d79072502fe12d861f017e12940f28c1f04862d947f640bf8c3e012412d818b00723b241b28393031a33a40f189a880930f641d483c5017e012412d8bf51c4203a40d18e33048503a60c38e3301d10f661e28bf5054e062c05e8e8d05d60b440248039216609743b7828f051a121421083d907fa235c8874485817a012412d818b00721114200839318ce110c1968c9f06763e721d4c3c505d60124309860d075218f43df90b3078a02f4175825b03162fd48718e331d190ea605e83c50c1a062c5fa861321f6239402480bf1c8e0b4401c8361072614cc2738377192a0ea485988ab084a235c43843a998f60ea420043c5817e01240c640bf83162fd405e8e31090a0bac2d1876f0a3e0d9461680bd0092062c01c836308020e4c3b783c5035e02fc1bc83751dfe109422288d71545168e02490b30a3e02f40c58bf500723354746451f890a02f4024825b03162fd447582a7051a051c859448586ca187a0eed041054d02f6298825b010f3d5c32d81dc80930124043861f02f205fc175873b04b6062c5fa8039054e02f41b38c150a3e12140a7451f9c4208247ab823f099b3a34249c8a1144d053e24987df042502f601c808717ea0a9c0248ead1722235c30f82eb1c42096c0c580bd090a053a05ece2104123d5c25e8f370ac6266405e414fa08a3b4c05ece8d144d012601c876b010e2fd4153861f02f205fc1758c2d0e76) (ReplayFast.packedGroup 6 0x9ae27588b50b563f54206844c84d325e4517420b944a03244b741a792e603245144195804e33f44f18112817b0e4474b820b041a02f401284991e22069a05ec20d143608341c68571017a082c00d8391032a418c74b84431c32338c13441958ada1fe42b8820b003613bc276838d0722110c0ca823f19d2145c1b342699fb228c2131ca53148a006c2a9838d088a098c1dc835d003a26d449542638aa611141dc88cb1035091627e8da2844b0e343e3421f871a42ba10ac68b146107de2b583f5031104660d58b6f084e040c2778ee103b215b41c8811914361e240df8289109207840f382290e42075e1b68366823306ac2778ee10056109c08181d907221e2419e81bf051211142208849070e079c0978b9f058a30dc08c859083a70cf473d8b52835706ac2778ee104160e443c4894d03730e3445041ab835606e41c88cde8373004c3aa81ab89de3b8427681ab02fa05dc3ef809b162a06e20d5c17702fa00ac1c881ab03a63d3c097899c83a736c42ed8d7a835705f40bb87df19ee06ac2a2850683733544105856d03fa154c0288cd9036a24bc5338a8f003a111c27f835d14f506d65138971125e299c5478a71019220ea0d5c02b19ee07ec72890db0029069e0ca8a1a817b02f40d3871102d102f61c881ab004a2e6c37a8709017906ae0d3856d09da27e41fa83e71cae0ac46a9839114360d9c1c183a51406065483185cb0f91069e15881aa831315c44d54157896e30e206fc1010b0a32fc06f84bb054e0aac0ae828d02ab1d9c06e80e5120a255a06fc101197e16140aa819f0342068c0e980df0bc62f6c6fe826d001a004c41b876702ba3e3c2eb40df81be055a0aecb5b218d037e0aa819f03421d9c41b80df03a6040465f83910b0a0a9c5ad82ab0b5225441098f97094e34a446b84431a3e159a0abc155033e06843b3883703a6040465f80490722161407e82cd051e0a2c3e48dfd04da0aac10984a7063637b42f540df82aa06840cf81010b0a183c30480f101fa0b34147828b166637f43b787bf1116443472281d3197e06e406f90c682ab04041c885850312055c307860901e205544db81a7051e09f40ae82cd1bfa06d20dcc4430d36159a0dac83702c7006c7e6415d81e206a44ab815d06ca249a0abc5850202058c8648957051a178c0d982bf02ae05767fd800482af0404734804902c603e4864828d0366249c3aa858512ae05747338157020232fc1c882c30cba0aac2d48213094e34a422188e882c706a40ab81010b0a058c07e8c190b0a09b43b78dfd05160a3c0808cbf055616a405a80b1035e06a41c7876707f6084c2bd8dec82c7055c2c28189020232fc7cb82a702c6027c1b3418992a202cc7334163851a089481c862682af04040248cbf005a06d20aac4e7016a0b0a0a7c65d0c39041e1478297041d040601881011ad60ba408382a71499041e08085850062185408385a91dee058c0a6c38f1141041e2d080948203041c1758031051e040452e41078c2a041c0b18091020200c42c287ff029a1684615811b029e09b400986a4829f0ad400d82ad1856014458183bb0d69053630a810702c6024408080310b0a16a41dc801b129e0ab415a812d90fa1ad2083c101006218441c788d70722236c2c2860b025a05340a782e90556041a0a7c8d704da00446e383cb0406201a0a6c38f0b0a02cc6a3814d03a20ba44ab412d8b0a1ffc096814f051a1d9a0a7c10100620e3c46b8106825b0e4446d82190722236c42f41018b820bac0188cf717221dbc2c28101025a0ed463b837d09be36ec2c68b28825b00c45c8858502023a3c308860b19ee135c2e082eb0b1a18540968fc50ffe16846a384e70cde136c47a82aa806300c40a785850ffe05545d4883682ab16140aa84c307e216a20aac61506ce1844018838f029e161451b84450b8234a42d082eb0a1e379a03fc48f03ad00c630a809100fe002c0b18367009216143ff8b8b0062006c604811b07ce2682018c615012201fc0b18049171600c40068de9029e184417589db0b820a5c2df859d088612ec1c684f0829f16141358d6b055e18540a781550121053e0a783f10b420ee42c2826b001a35ac17482b5055a1ffc30886150c1601fc1358011055e1d9c15386cd1756271c10787d2829f3a7c2c2826b001a185403fc163012216141b3814f093e168403f826b10a6004c5bd835680ff053c2d0816301220d9c2c287ff00fe31f41c08371115610ea03fc14f0b4212ec24f816301220d9c21385850ffe18441688157056a0ba4131818913b60bac2758299052e046c7e1835700fe06cc371848f1a9208546738e8d20ed0626048816306ce053c2d0818902af16141368f6302ad06260a785a10b0a1ffc4fc82630e0e0e4c622848f13be09141ea414f8b0a182c308809102c60d9c0c4834d0ffe16a41f384210236053c48e87cb18120e4c009807f173603142478de913be08541e3414f8b0a02440b183670c1618440c4834d00920bac147814f03720e4c06282ee837309b426d838d0db1053e048816306ce18440c4860b05d616fc2e0828f0b0a1ffc2d4834d08420ba441684f10726123c4ae859d029e201a0c4c16301220d9c2c287ff0c22182c1688d6b04d6214c15a82e900263024175821f03120d441c087ea83130d9c0098c09084e0d5c2519007087242420b1c5850372)) (q (ReplayFast.packedGroup 6 0xe44002886504a6006c6378bc718da02cc711821b05663ce444f813f123e1de209fc811027e2152129c253072237ca131c021003a242211cc2391405091e82a89be848b3a0c75341f99c3207a43e041ed91ae41ca0e4c2111b360862089c0030a62411477481c880ff000c7e989428017002c0248f311a15002e00580f11a1a01fc0898f17048e045e02486a882271434113807f001603c41748247143501fe685807f001603c46a6407f8ada12e42868efb1f2e03c40fc865d1005002e68580f10016143403f81ed044e0ba47ee861500260124089811680ff07b4309807f01e2143468582270bc6003c001856900c209120f6c07f01e2143468580130102089c2f1800f0596098c39b81ed00060912131c07f01e2342c00984a1097236d412241ed81e2342c009850d044e178c04082cb0bfe3e5c77d800b001e01740f6827d00fe1cdc7f4824483db197c32e815d1bb612e41e7407f9a1614340098227001e07b4155877b1b6e01fa0f6c2ab00d21434685800b002602040248113044e178c7cb877b05d2197c2ff831d142a06842b48361003634ac211885917d223f40f6407f81e2143411385e300fe0aac30a84bf0c1e0aa45fb902f1222139c6ed407f9a1602042868efb044e01fc79682aa80ff03c40248ec7054a01fc31342458dae342a10fc0030425082e2b18dfa83ef0e1447741ab8142119a0d3c74f10e627dc41f4189881e10f20b2c04321cd04ae001821882330f5c4e583d315c902f61758c00814b3c1c11540a3a0ea0a9a048c8d70f9e3b3c627407b80760dfa032c0030722239a001c1b9000615b41c6800d00f61b0a006ce752121000e00182a3043d000e001800d03560e44107906319c5008e5cd812b19fa00ec052400d8006392410684ef09da008c00d85710006003403283ff095213f41dc838d0ada154c048835d169e22845478da314cd02460328003001a08341dc838d0ada154c4508f8c80cb06e41c8802300061fe41b1892f1cd625c2006c023071a006c27780030ada00340c480a2801b0dac2c08f410aa600341c880650ff224bc4b88a8f15162a4406487b280cb2fac2a98a67151e2a2c5488a5f07a10036467835d0276003453340238372008a018c38d06d5008e0018a26801b29ec5478e171375001e0c681648007001c1468002800f000c0328007001a25642b684ed0aa60ee42b8856b02d2145402484fd0f92368c2278a94801b0244003800300ca02f427685530046003450d801b03120ee40188169000500c6122881e801b000c14680bd006201940038023135a000c0068a19012212d451483dd06521bac38683e7144a15f41ae8a22806302f403280070046024400184ed0aa6006c0c483b91b4613f440f80308123000c2b68a95145a006c0c483e70ada2a1c27784ed06ba2a0424a8df8800f1ec4001c0910aa615b405e800700ca07dc131801b17d6000c54e893514ee0f6c00e83290dd61c3403283db0ada13b41c181a7067e2a04202840b150e15dc22483968007154c2b680bd000e01940fb826301220e3400d8beb0006007408c86ef0e7e1e8c7c08a83034e29e208cc32902ae0ee45448c6914f1000e1c685530ada02f4003806503ee098c00d8beb09de13b40014091871a154c2b680bd000e01940fb826300362fac27784ed0232082c001c93721da3e0439e87430e1a1bcc1948b950006245c0488443125a10143da41198aa615b405e800700ca07dc131838d17d607f449a801d006e0c9c33e86eb019219ac22189770ae2101408c8bc51415098e4908a2d145e00747c08ba302ad07de1c681f68233001c05e84ef0ada13b4770811904c507de0328007017a24c42b68a9517d6154c0fb8a730417007419384470dd6125c3358eb9067107de0328007017a24c400e8a29003615b454a84ed0aa60e0c0d3833f14fa102c5448dc8834f13bc276857107060cfc3f0885c81230fa407b81a7088901962b6800714da001c2b680651eae29a475a8a6e80cb082c00d800709da01942b881f70a2a35740248d170f910196105809100ca05a400d856d09da196c3b485190a29024600384ef0e22169c1fa87ed0ced0196105801b000e13bc2b684ed0722154c032826d0be2196c02480910a4239ec39e835d0e1a09ac53289b914d228d42be8a6284d70f9c135426d8416006c6ae84ed0ae21452105c007143d069e330826a8063082400384ef0b4a228c23c86610d921054153400d9f4200c43884007801a2dbc19080bd09de13b410585710ad60d8c1ac8007052e2d3c49889bd14fa069c4b98a8514e636f403780ed006e1a12105c00d0ada2a52006c363051209b427784ed0ae215ac14b820b071a3ae400680ed052a15dc136828906b2154c2b683df07361c3c39f870105323e044bb4299819228b47e88a22852f0f94702826a801b13bc276800d06c615b414a85931eae0a241368b6f09de13b41ac8495052e273c4ea88dd13990a5e27684ef092a15b42c98f5716de03244b2896111ba257a14ac9f9051209b41f8836304d10a261b180bd0ada24d405e828916de24dc48b8553017a24240b38b6f169e3e043a186871ae20d64495428f9b821a0c6b8428d8ad60622136c26d05130fc44fc426d85120e4427684ef04da0e341ac84950f5611743d642898ada0e447ab87ae84db13bc276800d87ca0ccc00685710ad6) (ReplayFast.packedGroup 6 0x170a10dc56318b5085612e89fc83ff27ec03141f58052327c5cd82e480f7010403d40b98172238a0c9c193172506e625e81b883df086400181df89763aa20ebc0b505b600b422241c38cf21d320dcc4d3019d06de1dc8d9d184e0a6a05fc0bf07020d841ad86150092183c299831d033e06840d18c7d1ef6006c27381750b3e160c1b58443022a088205fc35b0c420e0430a85330a563a3400581b70b3e160c60184451b7e16bc05f41b786b6188474685330a56139c11a82a7143502fe22288d7017d06c626c8550833315842164197822a383c4d84185809239d20bfc5b10baa1654324830f0d0105be26a8161897a033a0aaca470fba09643f741238092169a076c17902fe06ca047c4a3093e033a040c9dd0bda1a52033cb6f06c6000c03c8fcd097a15ac2b8801f0c6e019c6cc8081002605bc8594081897a000c033833307ca3c2c5e7838d0bf9019e1c6832f0889007e23a80ce8003259c64f8385176630cc1b0838f000228a41dc8005040e232451589fd095a1324033801f135a0fdc1f683590ce5019e0618067015e0104014808f0d061a2437b87450102283c6408da10be228bc1fb90cd07621192040c0410102021451183850ece13fc1a084191b3e2892000c001153a353c1fb8d4b077227045438a9501da0d8c1ac897702462a02000cc9f008200040c2800502063d742528041070a0d04209815510a1000664f89c101860104014835901c2039406e8a8112ee2a541c283411766101478f8c33150e0ee42bb8449072e1c4c344800102c20bfa0c2c899151e171c54c417393be255a0b7c27d05721a520a2c39d0c1e15844f841418972086209fc71f111903560d48ffe815302a406a8bf11959048609f8a5506b2353c1dc83631a960484525413f8b260d641b08a5314aa0d8c4d88a4f149217e425986b30e861a1c4b48167003e35c2091c01f02ce0a3a090c9b101da293c4b485cb1492007c14740c9819207fa086c6ff1b71033e278800309ed02d6794800318c5029608a89c280f3201c0528079019e095c3c984e90c9e094c00d81c3086e04843c180b50f2e012432f87c9020a0bf43c785c104fa14442f187911c3e1e1205ac079019e029412b80b50f2501e606780a504a601e47b9810d028a094c03c8f731026033c40780051d26109c0e8831705a21e2c67a87c903562022086c00500f23a4c213825303a20c5c1688f73019e02942a98bc709f202243bc880f102604dc2cc81411cb607c203cc00504a6074406780a50aa6006c0868cbf024631b40598c6f178e0aa467780790c4e1b7c04481ef10961f2409f84e9135e314c51e413f901e3c8c0b7412384a604340678173027e203c091843704a632fc40980050f161f24050818482e7029412981d1021a0c7431781b1197e033c2a981d902e6203c0918813086e3b64400828b135e23843c585a718a60f9c3e487d51c9a44120b9c0a504a6043465f80cf028b092c41f8843016b13a405a410d814a154c129801b021a39920a0c7250e662f7c39387570d2e1edc19887c90092204a09fc0a50aa607d2086cc6f18da02cc7da82a8819f201c052825711fd02ae5b387c8814b201c052888304a6006c0558f3d0552043417680cf1e5d04365de877a819f02ac00d82530cc6329c0cf8cab1e7a0aa45e6838d16ce00142328c5b14760a2c82b40ab84a6198c5b3800500360ba405582a9124a1de477384cb11461c2c10a40ab84a60ba4331801b01560bb42b940ab871a094c0028663003602ac5ec8e93034240b4835827c8157094c331801b05d2228c5b3839113b60bb40028b471142042449783890e162dbc0eb40a5814a1f24441838d04a6006c02482ed1e5e138c1c880ab0f2e1e4c05ac59903e102ae129801b00920bb4797816909c6001412480550156110c46b892e8157094c65482d10cc6418c1548005039a012400d8f49025e09f42e989e50156194421b81f1197604dc68c859904ea1c8c0cb877110cd02ae83180490036227441f864919de08e41208141051602dc4478b150211029605a80a50156219409f889b0112058400d855f1ca2337c5ce8173113e0eac0a28e7b0d2a0b640868891019e16840cc8105048d066679c8e2309e5033e27c840881570e344508b4703be228404483830332221c05580ce8333033c0cc8d18819f033c34686971f0902960db8383016a06dc09f81b9014a077e3c287930ca2094c331801b0f16041416c87970d7a117c3c88531177217844138f2e814b04fc02a80a504a604fc0dc8663000a077c785892f08863d24124801b043614441358f0d20ae20fc22f883c84d7111478582a9000a006c26a84df0516145486c810884373d0c154800502c2006c1798c5b043629fc48a828b1245086e7a18f0b055205842218f4904fa17bc75f8eef120e224c269834683bf094c331801b0ae6376c17640a584a600140b089251e7a3a4c26f844305e6094c0028925003614c40ef8f2f0b0e132c78580a4827f058409f8252836f02d43ca805504a606dc44d87030ca2041465d41b782c204fe5fb80c505e502d61c880b5071e226a05ac39110ca194421b80b5011206dc24587270e4a1a5c5ef8962816b0e4410d884104a610dc32881b710ca051417c800503a2058407380a7016a1a84444848b027e225439187050a7a0cd467b8b7509f2041441282468437)))) (q (q (q (ReplayFast.packedGroup 6 0x137c154862b17f5027603a809b012e066c0b4817d02ee001404e8103162a0aa43ef8cf70f9e080c4109097103901d604d817d02ee025c015816d034e0aa41c9812700ea06ca0d3c09702da001404e416d9c4a0aaa0b4c18310560aaa095c657038903662d39088813b0dac5a3892e812f027404b84408167060c0bb8d42812f025c04ec0a10679025e3d8818302ee05f40158ccb02560b8c04e809701b206cc02680b30caa423c143412b8056332c02487b1030605dc0958a05088a2fdc644835f08d904ae0c1812b17ee1112095c02b19963eea084c12b1d2503ae2578c0e819720c442182d71065031e00a81e319d9019e1de8e01103100d607e8067022e088c3f88d8d09f2138c21380350092031c02482d1072633a47588775109a3a340d3853b21d5031e24689ee806b03f4033811704461fc46c684f9011e0ac42138035097a2dbc1b187c5018e0c4c151801f110a3d1c08480ab1e2609a2063d0d505e20a3c1538e4713b6419a01ac03501fa019c08b80719e2628ba01ac16901fa019c6c684f90562109c08b82231c62045c11188851e261fc418982a3126e02ac06580c7003a22145f581fd04d228344818a97153a0e2401a85f70be607540b689c3065629041ae86eb01d62a0c356866909fe372403882850aae09441bd828303b505a607e80670fe2045c1118d8d09f20ac40b481bb07123c4c4a9878883773c3c0b6c16d05462f2415f416d9bc6382a0b4caed15ce3ad4575411791b6086a033c0fd0006019c260816880cf000c03c806707220ac408b8b47127d045e15885530ada000c03c81070722045c5a3894a822f01e408b81570dde1cfc7c08b471291045e03c8b471289041e00e892081fb03f4001807907220ac420b40fd9b1a03f400d810711aa1c6c11182fd04d605b411f40fd9b1a06ec11182530f42235407e8ce9047e05b41c940fd84a6235402487a1083a023c25c83650376158c08b8f311a1628bc13980fd0416428c24682a484a706ec1e1827f110906ee2b1871b04fe316a083c27f0ac6316c00d81bb09f2023c15884e3084e088c17e826b091e12345fb80f304b20c2c12f82c121f6041c5c182528617006c0dd808f04460bf4135848f01e6363412181a917022fdc609427f84fe187a17ec3211d1909fe17e81bb0ac6363404784bb06160c841138e8d01be09fa185c01b04d632c44cc42fd8376158c6c6808f0c3e12ec3d88fcd1c2a388c674895119620e4a0ddcd8d063606ec17e8619047d06ee0dd831b1b1a13e4158801b047e0c845f6804d01be0e3c7cf844283770c6c02487c91b1a13e415884e3084e0c3c18a825910ea382c0dd804d01be164c61a85cd17960c2a18dcd8d09f20ac418d801b047e0c8486a8e0b11460132190c2390c850c6e27c831b21aa1db43e588a286372fdc75842fd884e138c18a88fb05f90c5602487c909f2138c213830f10ea06ec47d875e861f2fdc1518ee285fb01243e485cd0c9e173c3ae875b112e1cac39a90b70aca14ec41980c5107d09ce1398a1c8333183c0cc42e383420b8a0ebc3f103ad0be6014885685db3b6c20142b7894a0ada172c45108a50b8e0d783be85c314cc4f0424f849e305a165c26108d10b0e002802319c6012467e803f0422000c46a4023804e10fc67e800f007a010401d802314721c2c4f182cb058614a429782d9a21a110a161c2c3059b09ac32142c380920e4c6748d0b1ef618cc31c8c4b1a260b0a165c049071a2fdc27d8e310587322450e42bf93ce100443d42b984723dca159c4f904720a82157c2391d050a962f1902f09050a6e178804905dd0a6610382391c8608a2145c50d06de089a040c27d1a0a0204501427586e20d9a0dac269126d00260048079036a000c7188079036a000c00482611da10896104804d016a0a9c20f80df1a6d06d6013800904ea01e2088c2610451002603c802702220864107800309aa3b241128079004e044410781e10432000c0048f2b0c8500261128111063e00bc0158009088611141f490d906ce0dc41624009804e01e40888219063e2284145831503fa00bc015800905321e04493847f0af606d214cc111044a009c03c8219041e000c0f086428517006c1128079004e044410781e10432000c18f8bd91d060684145827d0b8222a413d428b8c6e40b44cd829c844b009c0888079041e076418f90de822301e401382a30222089410f411180f20a641358bf70546389421380c5051622140888ef885170a2c08a42998a4a190a14bcee30e521e7412886fb105d098e1318929003225b214acc8921210a3e88882f4817302e41c9428d99fa084a144c8d704f7110c526417f82fe1a9a055c78304f606740558784814b383c052424b8546418a006c39100f21e244428289037e0a34434800d0496198428d82e1084e3172006c28d11420032146c28900f2418c1518ca905170b9c82e42898f92221429f838d110109d6769822884db221444082e310d109ae03c8eb104c238c2129c2530f05098603c801b18de07647b8838f21bd0966329864f10e9095e20f80b484a7211c12c88548497000c3fa424999fa09da123cf2b04730e3c1238239009e001415182491e26012465f82e90f922124130885a8493220443b8848848f0e442b1822318b6236c65f4239871e08e43e6880684730e440fe8079046b131c51542219f2a) (ReplayFast.packedGroup 6 0xa2c16487c905be2872060c0bb028a410a05dc1830182013407880dd01ca016c1ad836106ca02ec11c806705fe03f407c85ad1ffa05643b782d3080231aa07ec9af1dba241414d40c181e2410c06f839d0c2a0b2405d823900ce0b4c295860f097e0e1438c851b054e40bc18190750a6e042205dc0f1030601241ad80ab20860132055c0a100b2016c0d280dd13e6433422d8ffc812f08e41534067871e060c033812b0a36025c01c8615018a0d941c080ab0b3e10b4153830301761c2c14640bb8e8e11643bb40ab812e00b4062865d00ce0e7425f8829031e43ec2d48583039621ea04bd04300cf0d840c180ab00ce0a8c09f80971cfa042c08a80fd20b9025e055887a80cf0a9c0558067025e02ec060810f012e38c4236410f81820e0405d8067025e060c055851b0cba00e42998b3b187e186c08a81e91a6e05f41e089e70f4d03061c080670b8202ac28d82d10182197401c860d21f60c12060c1830fe20e04033812f01560bc417a81cf1a2a043c0c088c51b0a33f402b80c0821f0bd40e782d10a3608dc16a90290f4d025e3698c89039e13ec68a80971fd902ee03380ab07022e4479d876f1ce622aa033c0ab0a36110405d82d107020d6c3d3813b00ce341c08a40bb81560144220908900a211043118115039e00e40158a5a8157060c1b2810f015604c401a80bb17ee05040118e311f9905067698e8d00e104c605d8e251c6201c2087c0bb15a102ae1c080ab0872100c712810f01760bd2087c1cf007205e41538e6d0e9633da055c35b015601a4712879b18ee21640a982ee81570d6c1c08365030600d405d8e6d067e02ac200849b021e3a5c1768477109d043e67983b903fa1abc78981b4815702ec246842706ca060c079810f05ea0a8c4428f13036a02aa087c35b08e20b9407980bb1cda123c01a848d0306043c0bc814105460b9c2e182130d721f7c0fd85ef0261050616883810a361b8205dc13f0316050405d8b9b1c0e0ad40798e31216505062958533005a04fc0c587f10c1a00e432e8183054e0bbc820902f07020d6c63b814103c206c20a0c60d0f4a00e415b821305da050467e418b827e00e423086cf0a66267c2ee85e30a12060c508817d1d1a287209fc18b0a660314298865f047204fc18e844303460e4c59d86cf06763dea0c5c533018a14c41b0823903060a8c174813f088611141c982e109ce0e842008cf91769060e0c184f902ee0a820c1c38d031605dc150818300f215bc2b48531034e0aa44368f5f214609720d3c18b12ba201a0cac0410689062e2b684f8830701d4155417d85a6178c3694177847201e41c7816d914242b20b4c78108490506008870b05d904261849112816708c46be40759c4a04fc29885290a5e198c1b0856910da01d45b3800d014a0fe42c58a2711ae29d405940a586d63bf203ac13f0a62042471280a500f222841518074814b04fc29886630ad221b41ad83611c4a02941fc8a2908ca31dc1cf82f305ba07b209fc3611c4a042411c813f072605040a2c0bf06ee05120a0c1090472389409f8049013a0e4c32f852b0a6605046b286cf063a2cec28881a1094a16f446b879b022a202a0a0c2390092027476383930cbe0c443f8860d05660a8c0a08ce91366084c67185d082833e5411d84a92166289c08a8f0511ad027603c826b013904fe82181090472389403483931bfe2f54038809d00f1042609f85330a5614c485e8f171ee6197c306822d090e04241088e97173603cc01f8f95002a286c25480290036232c09d887a827f04fc2438e6d093a0d6c1b08e3b033e04241c88f3d20c638944668140827f121c1ad8d95027e410c3a08fa6827f05a4712810900d2228409f8c771faa067c0a982f3062d04fe108803f00ba33f40148403027e2a2a0b4c06902123dcc02d8059072239b429a850b1c4a091c168851b0bca059644088850c0a21fa0a0c0f30a060dac0de8a8a8213050408486630955029673e80a482130c6408487f1118d04661eb811915cd04ae001871a81fb19945b3407f871a03f4001807907222d1c450807e824f182c00f40f39d2e0652049cc9f18cd01ee1ac84bd01263c8403d82f881db03b438540d989a23652059c5ef08f9029e05a841f09a2133c175409b945a081449a40758c4a1f243c583a2805705f40bb80750166029c10382090056026c51f81e10b220e04326409b81e60a9a015c0f3014e05f40bb87df016600ac04d8b1501ae355409380d919aa01240b281fb1f5e0dd424e84a505b61fcc46781b70ea503660be8177014e1f7c0c1809b00562c5461b8049012e05b406c412782fa05dc053809b01e601d4104820701660a9c76983830c9903ce04d8097014e060c0be831d0c62389402481770fbe00ac58a8d5518b2332c07940a7816605dc0be802b101a029a079c5a711ae4222053c09701e6029c71288a0814f03cc03a821f0426062c01582a702da026c0598075012e05dc0be802b01121524093816919ee06cc43186f90402029c095418b86c60124015835d012e05f424882a70c6218bc5fd8c7f013615245978cf71f42158c3cd416d9aaa062a079c075012e087c1098a27003602cc03a8097030605dc0be802b02d238942488faf1c16023c3178ced199203ca0b4c26b1f5e0276151829680eb060c0bb8d4300ea026c0bb817d00560e0c04e85490e96)) (q (ReplayFast.packedGroup 6 0x600a8385071e011c002805b01ba0394000807f00c2020419984a10876035c3fb90b28103038400a80e501ba001402d838500fe018402380f106b20e3c2fa89ad1f9a10d415a83a7088501fe0008a1b04720e3c039c69b144d00060708005002a286c1c780e501ba03fc2d6807d00ce289c000823901f5019e1f28188802b001402c805b01c20374072801480c33fac3de405f92ea25dc2ad8966802b0e140788014808f001402c805b01c20374072805f008e01840338385002b0d9c00a80851bd6112c2f44015870a0d9c0428deb002a03fc22a40678c8e017c033843f0b4e107c0028059071e07dc4508073163e07ec694827a80e70e4449c8a1a80cf017c2d38d5d083e0184023800500b2016c07080dd01ca191c1c8859d04720a9c033823d11060e3c1c283670cce2284337907f0a2634a43b38589088604741fd8a8f144e040c2ae8e910e29019e02f85a700c2011c002805900b6038407280671f3241a458a40678c8e167411c805f0da60bd40888a1c80c3017c25f835b000a03c4023805900b6038406e80e50b4e107c6ae8d090b060e3c1c280ab06861df42818443167a443202fc05f00c210fc06f82b9054e1afc03386110c16065435f806705a20ae43238391071e28dc3e786711099019e06e80e500921df4070887d071e110c2b340618572037407280490efa26c41658a1a80bf017c2cf80050c8e002c0ee405f857201241c7836b0d85011e86784c31a96354c0238d5d0b5d011e002805b01c201640728ccd0c8e3e646a5835902b6354c1c783610722235c33885fb1515010e0058218803f00ac3aa4011803e0e04008800f00fe12ec0678ee109a6107c00f804719d20e1402140478b7a16e435f81a117e60a9a021c8d705fa289a00fc01f0562004403f84f9072600ce11c8225054e2ea43c0401f802212ec067841f1d0a3b84005800f0cba38946588491054e068469b802d129d004608b84bb00060aac189812704ad003e25d8033091a007c008800f000616dc2b1808f016a316c2f18a10802300440238043001e000c74640118066017c1c0801080bf00cc00780030072086a008c0470086109c2c984e300221dd43af88b68023011c00780030086109c2c984e30eea017c00880610e91017e3af88c0808f00cc0078003018a086a008c539002100ce27184270086003c00184a7016a1114023805f0066237c46887ad04a202cc45240338f12164c0e380330b9216d42d988b11a522362019c5930da200ca030c7570b99017e00780030086017a023c00f0006010c023805f86d20e4a023c44507ea011c04480a71f99011e0238a33001e000c2538043097616dc047839306fe06bc16c4047816a003c00184a7088a0fd41dc84d503ae04ac1ae89951312256c4bd898b066e0caa007c4bb09f230c40074043806a0e4432381de804704144d840118c9e1592007c003000a00d46a4400b8016019c2978043030615bc2b48011008e2d9c0078061157a3fba007c047001e002c00883830ad215bc29785290306000c01189db0b761afc1a084e0808f003c005801106b6019c024852906c20e0c2b483910ade0e3429780430306000c14d82a300ea21b422184450fd611f402386d7162a01ca023c4df03f62cac5ff400f86ca002c008835b00ce01241c8800f071a14bc0c18ca9031a33f45a8821f06d60a540a88a5903d20b1a007c00b00ce14bc29480430722060c0018d0b044e003c2b7856916ce1b5c0308fef157a1b5a021c00b0ade14bc294854500ce01241c881830006011c76982a70086081c2dd8080808f002c033838d008e01241b2852903060a8c65481cd05ce01d415d81870456109c081807d110a0474457864b1d21011e1b2800b00ce0e342a28183140609040f080d5088a02ea021ce971da50046005806700920034005818300be087c0f58fa70ade15a40f380111fb21d0400781e31a16011c0218067009242cc0768ca9043a287202fc00b0306081c02080030a5214bc1c680c101761fac02f84452102110a060c00b0306081c2948067071a14bc1b08041007a012400182a30b7609bc364805f0b1e099417d829b1912110c53083f91cf902ee03a82a6816707946744067801614c403340738306002c2b4800300ea11142218479211a1002033c18300ce0a8c011c023215d01be13687c880cf002c011800d0165008e1c6800a803331dc63f82ee801702ec033818307260d84060800b040e33a400c82a300ea190c2228023219500660c1800b00ce02ec1c9820719d23a3410680c106c207f400c84430046101462082a7088a100414082151aee1ac451040198306002c03380bb0726081c67484cc8017019c05d835b0726060c0058209097200d467480751d1a0f3c72c80d9035e108c12d400b80ce002c7588182801702ec7188ec10176019c005851b1cea006421380690cce0e5447c4019a22643ac127853b117e1e7c0e381088017019c05d839301820da41ad836106ca04fc07c86211d1a002c00c89931312243c07e86eb1cb900660378ab716222be44a38ae900e6006425b86fc80df03f4375810b1cba2b845568adf00de1414086410b92962514657893e81fb19ac37b80fd1b720b3c4a040fd95de01cc55740f98306084c03380bb0726030409f8ec10176019c1c9837719b20b8429980c1059a0124715813f1b9a) (ReplayFast.packedGroup 6 0x369c30a806e80cb0d9c02dc50f07020d5a018c001193d000e0018882803b0e344408003001a00043c488a1168e194468c81331975005e21787a880070e34001801705a20c1c074401780060c1c00b81850119005e0018307001a116450e4003871a00c400b88bf0006285c006801d0b4e10cc2228b08803b22fc1c8879f038e285c21588bb1186007473a83e2803b064445e40038062005c50b88c307221e7c0018043116632242ec838d117e165c0e388b91c6e1a7c21587db1176393c45e8b8d0911005e1c6806507720284001866300863cbc2a085431a8a38dc1aa81fd0aa60034051809f002e024c10384df138e166c048870b014a021c02d84430322119400e40a598ce289a049c0a10722000c0218d45001a087c74b8fad014a07d47258a27007a024a052c00300863cbc10f90ab03fa154c5158087143e12c45b88aa0813f000c04f40a38006028c04fc2a3013d028e3eb80a1849642ba032c00d088a169c05240318006010c00680491c6e35148228541071a019401881151c1e106a04fc0210431026e7cb8edc8133002c30f409786b607ca04ac51d02fd02360068a1c8103003456c407d8f12033443440658086099a02dcaf115ca2dc458240218722018c0108f5f00c900861c8806300061c740ff800303fa154c0068020802f010c00b80031899011e4038005001634ba010c985158200840234043808600141b28391008615b40058211007e0d8402d8cfd001a07f42a9895b008d010e0218066803b2c2c5738945003a2bcc5b88ae680b7016c00283830016137c6a4406f831a09c2021c0030085016e7af800b0ada0842023cac3159a2dc456040338016005650d800d800200540068078802b38c400a8078801b005411480030a8a37640064017800638dc1e24015802a000c00d883900163cf400b852d0019005e00a80031072002c18f90ae802b005c00a803311022fdc17482e710921f24442819d02e221f404a819110fd00ce00b885b00661f243c48149109100ce024905c802f005436082a3063e005a00ac01509020e4a00ac64319d20e0400a40178e52237a000c06f002e0004046804700b63b0c037872f070a00cc00b838f01be028a037c0471435016e00b8868808f005c0884033802e044400b8e75002e0e3c0378017071e00040d5836b2125005e12380330472000402382171d0618c40e8805b0f02249c23f8017071e137c627807d149a3ae43dd407d871e08e474186310002016c3c081d1124e11fc0198047042e137c62781d91ee60b4403e90df02ca3bbc526407d84723dcc1c7839117823c4c0f88880808f011c403405b848e00cc03e838f07220d740508239055e3dcc3178d351106119402d4047806608e43bc4033872213e41c78001006606b400080330102083c04b84bb094212747958e830c66074402380db01c6027c04c80ff018e3fcc3ff8a30808f00040198081041e0e1426f81ab012e12ec24f8e830c62074403e8017071e1e0449380e706ce313c40280af06ae0a7475f8403008e383204bc0010066020425d820f1d0618c400b838f070a137c1fc84010886038c0b4408180020e4411c84aa80fb002c0008081097201f2040c00b000201fe10c8067801601e450d404d8b3e2b42023c009144d005e1b1838f002e0d841ac80470099016604781b92219013600b8363070a0e3c0008391009a08e41228bc70f0218c46338a1b0372180403c404d802e109c1c7804d00f242b2026c01706c60e141c7804d00b228c413b8443088a0f942e582c50f9219fc75d4059802e0e3c793404d802e0e3c0008f270099005e03380170022088a00bc017012e019a00bc09b00fe169c04d8081002e019c02c836306b20e141c780c30be2037c79d88d7191e29ec35987430d0e36f44b8409b80ce00040268176810301fc03382390002325c046407f80ce08e415580670002013466683630102025c03f8b9104720e3c2b382d104f10206033807f04720e3c34d407f847200041f5808c80cf0d8c1c2838f00020e44526806703a20914073863111ae0dac05780b10e2e404a033ca4d071e0dac03f8081071e0e4446f838511a214e40e0832d0002019c2558820810310dc526407f949a0e3c5fc407d87223aa202cc36100020e4403e81fd09f2016203ec80700fa08e400081ef00fd01f6403838f000201fc0f7807d06d60fac34d407f86c200040268a5280fb0e3c7938361151d019e12a8c6080c30ba4155405b96362b2c2ad8b1c80b3026c54c40478bea111200ac1d900f2190c0f090de800305340028015070a0e3c000805b01c20394027804704c208a441a888110f23dcc18b82af110a348c09b82d10c6218bc42487230daa1c14656834900b24394826885b04be1d9c0a18d3880b3000400280e101ba039448283011ff9011e1c78881070a00540008059163e0e3c0238647000a40c4221883510f204dc092872310921aec1198e1880b30e3c8564015871e08e4856800105320012000c00104c2005415c8228802b00041c8888304c20e3c00a806101ca001406e80ff0b5a01f4033835901e2016402d80e10c8e020411c831711420af45a2901700fe11941f68f9880ff320c1994061814e01841c78c9280c3001402d8385071e0374072806100fe08e465082a6814f08e4040c111000101fe00a80f106b2038474f85f50241))) (q (q (ReplayFast.packedGroup 6 0xf3402580d51da1000602480010cba03140199110800300040228009065e006c6168023003200a48598027004a00c41fe8be90ede3ef42dc81b904260182018c01d065a0cbc00d8e2107ca110c018812911e601ba018c443003630b463380590676057432f86e8804b01940128031144e00f46334001803a00241968a1b00f20004255404580120cb402483f3008a0074243803b0955011600e800907e60fb4197801b185a01240228f310126409412d4045803a00241f983ed010201ca004c02305a2002420083f9009e109c00a9091003a0124798801b006a30b47108093166e28b4441805f143e28a45178e11141d0026011800901ee2efc02240098092002400e8019008e2fa404890b2808f100c202840b0052100c01a90cb04ba0854510828112ba1ac2022c049008a00260048a1a808b01141f48029079901161f4800b06ce009c1b88cf7215d008e011861e8053007404840238016006c023865d008900662f0801908c2019a00cc033003a020c1cf8bb90cbe020403f8019010a00a2004c7c90012008a014c29b055a0fa41dc80290259021675680839a7e00cc042829a8033006404c8a1a80331784041845700320aec042c65f1771020e03f8085143617a4005839f07d21b7412d407fa166286c04e800b0dba0d3c01340778a0201da013c01d004d01de25a8ba5065501d64e589c5096a0c8c5d1852280d72f9c876832280d3125c643400180f60002033c01b0c3d001e008800680c7154c12c4043808639b202ec4f9046901360f0816a8097013403c404780162d5a022c2770d9e0e6430d401b8096010c46a80470086012c736801b06f20112023c01b0096010c023805d00ea199c0058211008601ac03490e9013d017602583610036002c02382111b2201fc041906f0086410a00dc00b1436010c0138f6506ca019c005807900363b44108805d00ea018c85188c480cf1f2402188830096146c442800d0042220401381c708d63d945db853b1069018e7b2804b008639b404b404b80ce010c005804b0fe2158c6ca80d91cb21e8409584d500ba06bc14f90f080970034021802700963d940058067042214ac29980630c1a184c7ca807700ba40bc0d481a30a0d01de00580670422012c02180271eca14cc00580770eca0a2203bc1750511018e021802700963d9400580670422018c295853300921cb478b805d03523bec60c82d3157d012e29585330016019c1088cd90c7e018c021802706ee2394025807700ff002c03f40638a66010c0058615085a06642c280270a9e018c4808a42812f002c6c58096813f002c1088d7b001608440fc8cd8813b372c0c94009801210a204dc087145a287c85d8ba6800300040ff409380020272048c0010599023600080f2811300040e9408380020b0a040c0011c6101f6000829680ef0004124406f800202e2032c00103e9018e00080be80bb00047bd405b800204f2027c0010679013600081468083000474b403f800239ea01dc00119c500a60008388804f00041c9402580020172010c0010f11005e369817d0c39001e0078f7480070004012805d007a018c00a8207004238940018007098600b43644003801a0004012805d0076010401e8063002a081c0108e2507920a9c67b8003009231740e786c90c6212843e1400381120004031804f144e000c4d6902701a2005a012c015004a00a4003c0211c4a00040318e971736001c0138cfd1aae3c747ef803b1f5a0a9c0cd81470799001e0008063041a002c0108e25007e13d4026806f092218c402d88c505ea3f3400386d31782020202dc00100c6081c2c9824300b602f415384a102e623b435f8e470eea0192037c00b0002018c106803f09ea081c71281a3039e090c17a805a80cb024451389ad1452259c0b387e280b70bf47e6404d801600040318021007e38945cd865d0922067c0d1804d1f160192026c00100c6081c12180490016040404d8366807f389431e863302c6124462e81a1054e23b408082f48043354c026803f06ce008402d803f0f62058c04680011736302469f847705e5016e01f804d1aa60d9c246804d001e158401f8021011a00045cd806300ee39c402d8207047e17a4041405b80021d8467e848d0ae6167418f8e5f03ca01f421c85c304fa016c2f682f100dd01f63c68a1a80ef0e041a48001009e003441a88790f1206fc054403f891e2e5c1c58001004a00fc0a98076807f00042478b97071600ec01f803d004a0084246838d070201f468a807681230004027824d0c521e6203ec001001e1c740448e971736057c0bd814b063a0bf412c8001009e287443580cb015a01f2010c001009235fc010800100c6081c046804d1aa63a5c5cd809106ce110424680c50126419402d40939a7e37a47c34091818a168400080630226167c01087b1040e0124046804d1aa60a9c0488d010f9102467058367010630a408d87511f150086246800f1aa600045cd859d063e1c7404884390b3e008450d83810036101c110827c8043000401080631cbe181a048c001001e018c0e4831f004201244d881551435019665b8064811b000474b83e71e9a0134246800f00c602341088a510bc2187408080c51f0d02360008e9707ce3d34007843f1b361c7423b8196809b003c005859d00860234026842d1a11023600082c3001e002c38e80430016) (ReplayFast.packedGroup 5 0x420c0018698800f003400b800b00260064001816f00f6001c00d8a2f145a22142fc8cb88033005c00c801b806a0052009c16f037212f478f8b6f199a058404785af0026000c021800d145a21f47e788848027058426884bd003e06e40178b6f004e2284674803b002603d4597803d144d005e25e807b006100260068a1b003600a4004800b145a31545178dd10046005c1b1846f06b2259c50c8a230af213fc1a58bb101d60da42648a2109be27f200bc921145a31546e88a1f00d6221401586eb00060d743358017004e0bdc51040298012002c5168c55011a187c44240239456006e0198b6f145a008c007802706d200a401c802d0036098c51089211452287c517803702ae01a47514039945a003c62a402d96de003c516802906ba00ae5148a1f145e288c1ed8107140100a61588a1a804728b4007800318aa221200dc01b002f09d401340038066008c001865d0072187c30e8e69196e32c44378e850bba0c94261802917ee005c1c089a310f609040d180b70922101c044800d139100a6011865d00722fdc00e80171cee2872012c0790051008e01980390006008c08a802d001a046443d4023805a03140018441008e00ac32e80230c16040466382a71f760a4c1c080248047197430b85e30072011c00181150056008c247800d098a0112015c04700061974062838105560a9c024848f08823e1c08086171c42178c1d68e2f074e00ac020846300ad012602380c5054e0e0432e803900923cec0809110809300e40018829001a014470789d0808f000c01c8196808b0aac15385f103c20a4402686030135000e006801d00721f242f880c50702018c001804705a221e401088691d8a375c09c805301a60c34117811f011619b2001c045006628b4062802d00721f2400183b90cba17c402481011dba067c35b8b8b020a01d2024ca2d002e2afc5698aab0012246403b4047806600b40a78cb10bbe268a022c033102d00fe02480090002045200ec01d110500f600e807c807700740374031803a3aa2015c01d00b500a600e805c804b00744e94023803a363200fc01d0b6d00260118009007e007a011c009022a0fdc0128e0304c6008c6fb801107de0ee40068a291456259c5128a1f1432302c07786eb1b821c345118d59080a3f02012c01107ee0ee4004803b003a257410988230016017c0128029126a29b454c806d141500a62ad8a6b141203244994025842628ac49089fd143e374c0e14023801200ec00583f70772098c0068a2d143e0cac375866b14421ec4513801107de248451586c5144900263d88009003300a4249400982460fbc3d88e25054e2e4400e8e250056)) (q (ReplayFast.packedGroup 3 0xc44240018002001c7128001002a0a8c00583b90b3228bc00780130066001c5168a2b003228a2005c0030b4e39f451740038006001e0038024801301e4490400780023ac400a4001804a003450d800b002208345178001002e00fc7894001802228bc0038a1f001226b41f0887b000201c2005c01b1436002c516801d11ee289c51585590aaa21a401081bf18ae1b9c0b680030b8a221451485f306a5006e0048a1b001628b4515816d054e000c2478a290032420c1b1837321660bd446289df0535006600184ad003a155400489ad11ee109c50f808707ba0cac37584e5012a221200bc9ad124204d4513401387e2) (ReplayFast.packedGroup 0 0x108001000a201c02a80088003000c00680008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26749 : (runProg 6 (evenMask 217) (s26749,get4 s26749 0) p26749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6229 := (m.poolC false [17, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u60 := (R (R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100) u124 124)
  have u28 := (R u60 (R u26 (R u12 Z1410 12) 26) 60)
  have good : Claims4 f s26749 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5195 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,(R (R Z7177 u18 18) u82 82),Z977,Z977⟩,(R Z2187 u110 110),Z3199⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z7270 u18 18) u82 82),Z1341,Z1341⟩,Z2454,Z3359⟩,⟨⟨(R u65 Z452 65),(R (R Z6223 u18 18) u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7556 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2707 49),Z3665⟩,⟨⟨Z711,Z6940,Z711,Z711⟩,(R u104 (R u102 Z2058 102) 104),(R u113 Z2943 113),(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5273 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R (R (R Z7206 u18 18) u82 82) u88 88),Z1063,Z1063⟩,Z2238,(R Z3229 u110 110)⟩,⟨⟨(R u102 Z288 102),Z5458,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1393,(R Z7311 u88 88),Z1393,Z1393⟩,(R u113 Z2527 113),Z3454⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1712,(R Z7686 u28 28),Z1712,Z1712⟩,(R (R Z2777 u22 22) u38 38),Z3756⟩,⟨⟨(R u79 Z743 79),Z6990,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2112,Z3008,Z4853⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5324 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),(R (R Z7226 u18 18) u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),(R u127 Z3260 127)⟩,⟨⟨Z349,(R (R Z5714 u36 36) u100 100),Z349,Z349⟩,⟨Z1491,(R (R Z7502 u28 28) u88 88),Z1491,Z1491⟩,(R u113 Z2573 113),Z3547⟩,⟨⟨(R (R u12 Z591 12) u28 28),(R Z6798 u88 88),(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7836,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z2837 127),Z3814⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z7051 u18 18) u82 82),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,Z2140,(R u127 Z3063 127),(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5358 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1236 26),(R (R Z7247 u18 18) u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2354,(R u127 Z3298 127)⟩,⟨⟨(R u104 Z392 104),(R (R Z5785 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1513 26),(R Z7523 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,Z2645,Z3616⟩,⟨⟨Z671,Z6895,Z671,Z671⟩,(R u104 (R u102 Z1962 102) 104),(R Z2880 u40 40),Z3866⟩,⟨⟨Z948,(R Z7117 u28 28),Z948,Z948⟩,Z2156,(R u127 Z3153 127),(R (R Z5149 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5201 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z7185 u18 18) u82 82),Z1005,Z1005⟩,Z2212,Z3208⟩,⟨⟨Z247,(R (R Z5394 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1366 u28 28),(R (R Z7282 u18 18) u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2478 u40 40),Z3380⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z6714 u18 18) u82 82),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R Z1628 u28 28),(R Z7560 u88 88),(R Z1628 u28 28),(R Z1628 u28 28)⟩,(R u113 Z2731 113),Z3686⟩,⟨⟨(R Z720 u110 110),(R Z6949 u88 88),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u104 Z2065 104),(R u113 Z2953 113),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R (R Z7211 u18 18) u82 82) u88 88) u110 110),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u60 Z2245 60),(R u63 Z3239 63)⟩,⟨⟨(R u15 Z308 15),Z5495,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z7399 u28 28) u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3465⟩,⟨⟨(R u79 Z551 79),(R (R Z6754 u18 18) u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z7723 u110 110),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u102 Z2782 102),Z3761⟩,⟨⟨(R u79 Z748 79),(R Z7027 u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2121,(R (R Z3015 u90 90) u124 124),(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1188,(R (R (R Z7230 u18 18) u28 28) u82 82),Z1188,Z1188⟩,Z2300,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z365,Z5747,Z365,Z365⟩,⟨Z1495,(R (R Z7507 u28 28) u88 88),Z1495,Z1495⟩,(R u49 Z2598 49),Z3566⟩,⟨⟨(R u15 Z634 15),(R Z6804 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R Z7845 u110 110),Z1871,Z1871⟩,(R u127 Z2847 127),Z3828⟩,⟨⟨(R u15 Z768 15),(R Z7084 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2144,(R u60 Z3092 60),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z7253 u18 18) u82 82) u110 110),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2361,Z3317⟩,⟨⟨(R u1 Z411 1),Z5846,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1530,(R Z7528 u88 88),Z1530,Z1530⟩,(R u60 Z2665 60),Z3620⟩,⟨⟨Z690,(R (R (R Z6905 u18 18) u28 28) u82 82),Z690,Z690⟩,Z1977,(R u104 Z2888 104),Z3879⟩,⟨⟨Z952,Z7132,Z952,Z952⟩,Z2166,(R u127 Z3164 127),(R (R Z5156 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5205 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z7191 u18 18) u82 82),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2223,Z3216⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5400 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1375,(R (R Z7286 u18 18) u82 82),Z1375,Z1375⟩,(R Z2503 u110 110),Z3397⟩,⟨⟨Z503,Z6720,Z503,Z503⟩,⟨Z1644,(R Z7565 u88 88),Z1644,Z1644⟩,(R u113 Z2739 113),Z3703⟩,⟨⟨(R u15 Z727 15),(R (R Z6955 u88 88) u110 110),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u104 (R u102 Z2072 102) 104),Z2961,(R (R Z4794 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5315 u22 22) u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1130,(R (R (R Z7215 u18 18) u28 28) u82 82),Z1130,Z1130⟩,(R u60 Z2254 60),(R u127 Z3249 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5614 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1470,(R Z7405 u88 88),Z1470,Z1470⟩,(R u49 Z2544 49),Z3505⟩,⟨⟨(R Z562 u76 76),(R (R (R Z6760 u18 18) u82 82) u110 110),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1757 102),Z7754,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u102 Z2793 102),Z3765⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7041 u18 18) u28 28) u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2131 u97 97),(R u63 (R u60 Z3019 60) 63),Z4884⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5347 u22 22) u86 86),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1192,(R (R (R Z7235 u18 18) u28 28) u82 82),Z1192,Z1192⟩,(R Z2342 u110 110),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R Z376 u40 40),(R (R Z5764 u36 36) u100 100),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1500,(R (R Z7511 u28 28) u88 88),Z1500,Z1500⟩,(R u113 Z2622 113),Z3578⟩,⟨⟨(R u79 Z647 79),(R Z6835 u110 110),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u102 Z1900 102),Z2855,Z3832⟩,⟨⟨(R u79 Z792 79),(R Z7090 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2148,(R u60 (R Z3097 u28 28) 60),(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5368 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1294 26),(R (R Z7260 u18 18) u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R Z2374 u38 38),Z3321⟩,⟨⟨(R u65 Z434 65),Z5865,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7534 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R (R Z2694 u100 100) u124 124),Z3637⟩,⟨⟨Z694,(R (R Z6912 u18 18) u82 82),Z694,Z694⟩,(R u104 Z2004 104),(R u104 Z2902 104),Z3886⟩,⟨⟨Z963,(R Z7159 u110 110),Z963,Z963⟩,Z2176,Z3177,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5269 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z7202 u18 18) u82 82) u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2230,Z3225⟩,⟨⟨(R u102 Z277 102),(R (R Z5411 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1383,(R (R Z7290 u18 18) u82 82),Z1383,Z1383⟩,(R u49 Z2518 49),Z3437⟩,⟨⟨(R Z510 u90 90),Z6737,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1654 u88 88),(R Z7651 u28 28),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2750,Z3719⟩,⟨⟨(R u15 Z735 15),(R Z6971 u28 28),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2105 u33 33),(R u60 (R u26 Z2978 26) 60),Z4807⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5320 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R (R Z7222 u18 18) u82 82),Z1171,Z1171⟩,Z2269,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5710 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1480,(R Z7464 u110 110),Z1480,Z1480⟩,(R u113 Z2568 113),Z3524⟩,⟨⟨(R (R u12 Z586 12) u28 28),(R Z6779 u88 88),(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨(R (R Z1789 u33 33) u36 36),Z7760,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u63 Z2814 63),Z3794⟩,⟨⟨(R u15 Z760 15),(R (R Z7047 u18 18) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2136,(R u127 Z3056 127),Z4902⟩⟩,⟨⟨⟨Z173,(R (R Z5352 u22 22) u86 86),Z173,Z173⟩,⟨Z1202,(R (R Z7243 u18 18) u82 82),Z1202,Z1202⟩,Z2347,(R u63 Z3274 63)⟩,⟨⟨Z380,(R (R Z5776 u36 36) u100 100),Z380,Z380⟩,⟨(R u26 Z1506 26),(R Z7519 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2633 113),Z3596⟩,⟨⟨(R u79 Z658 79),(R (R Z6884 u18 18) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u104 (R u102 Z1951 102) 104),Z2870,Z3861⟩,⟨⟨Z917,(R Z7107 u28 28),Z917,Z917⟩,Z2152,(R u63 Z3128 63),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R Z7264 u18 18) u82 82),(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,(R u127 (R u79 Z2437 79) 127),Z3328⟩,⟨⟨(R u65 Z446 65),(R (R (R Z6178 u18 18) u82 82) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7543 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2698 u100 100) u124 124),Z3644⟩,⟨⟨Z703,(R (R Z6916 u18 18) u82 82),Z703,Z703⟩,(R u104 Z2010 104),(R u49 Z2921 49),Z4761⟩,⟨⟨(R Z967 u81 81),(R Z7168 u110 110),(R Z967 u81 81),(R Z967 u81 81)⟩,(R Z2183 u110 110),Z3194,Z5187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5196 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R (R Z7178 u18 18) u82 82),Z980,Z980⟩,(R Z2188 u110 110),Z3200⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1355,(R (R Z7271 u18 18) u82 82),Z1355,Z1355⟩,(R Z2475 u40 40),Z3372⟩,⟨⟨Z459,(R (R Z6229 u18 18) u82 82),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7557 u88 88) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2717 49),Z3668⟩,⟨⟨Z714,Z6945,Z714,Z714⟩,(R u104 (R u102 Z2059 102) 104),(R u113 Z2946 113),(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5274 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R (R (R Z7207 u18 18) u82 82) u88 88),Z1064,Z1064⟩,Z2240,(R u63 Z3233 63)⟩,⟨⟨(R u102 Z291 102),Z5463,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1425,(R Z7315 u88 88),Z1425,Z1425⟩,(R u113 Z2530 113),Z3458⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6751 u18 18) u82 82),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7692,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R (R Z2778 u22 22) u38 38),Z3758⟩,⟨⟨(R u79 Z744 79),Z7000,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2113,(R Z3012 u124 124),Z4855⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5326 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z7227 u18 18) u28 28) u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),(R u127 Z3261 127)⟩,⟨⟨Z353,(R (R Z5716 u36 36) u100 100),Z353,Z353⟩,⟨Z1492,(R (R Z7503 u28 28) u88 88),Z1492,Z1492⟩,(R u113 Z2575 113),Z3550⟩,⟨⟨Z618,(R Z6801 u88 88),Z618,Z618⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7839 u110 110),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u127 Z2840 127),Z3816⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z7052 u18 18) u82 82),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,Z2141,(R Z3068 u124 124),(R (R Z5075 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5359 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1273,(R (R Z7249 u18 18) u82 82),Z1273,Z1273⟩,Z2355,(R u127 Z3299 127)⟩,⟨⟨(R u104 Z394 104),Z5818,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1516,(R Z7525 u88 88),Z1516,Z1516⟩,Z2647,Z3617⟩,⟨⟨Z686,Z6896,Z686,Z686⟩,(R u104 (R u102 Z1963 102) 104),(R Z2883 u40 40),Z3868⟩,⟨⟨Z949,Z7123,Z949,Z949⟩,Z2159,(R u127 Z3154 127),(R (R Z5151 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5202 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R (R Z7186 u18 18) u82 82),Z1006,Z1006⟩,Z2217,Z3210⟩,⟨⟨Z249,(R (R Z5396 u22 22) u86 86),Z249,Z249⟩,⟨Z1369,(R (R (R Z7283 u18 18) u82 82) u110 110),Z1369,Z1369⟩,(R Z2479 u40 40),Z3392⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z6715,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R Z1629 u28 28),(R (R Z7561 u88 88) u110 110),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u113 Z2732 113),Z3688⟩,⟨⟨(R Z721 u110 110),(R Z6950 u88 88),(R Z721 u110 110),(R Z721 u110 110)⟩,(R u104 Z2066 104),(R u113 Z2955 113),(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5297,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z7212 u18 18) u82 82) u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u60 Z2248 60),(R u63 Z3241 63)⟩,⟨⟨(R u15 Z309 15),Z5496,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z7400 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,Z2541,Z3467⟩,⟨⟨(R u79 Z555 79),(R (R Z6756 u18 18) u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z7726,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u102 Z2787 102),Z3762⟩,⟨⟨(R u79 Z749 79),(R Z7032 u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2125,(R Z3016 u90 90),(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5344 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1189,(R (R (R Z7232 u18 18) u28 28) u82 82),Z1189,Z1189⟩,Z2338,(R u63 Z3267 63)⟩,⟨⟨Z370,Z5751,Z370,Z370⟩,⟨Z1496,(R (R (R Z7508 u28 28) u88 88) u110 110),Z1496,Z1496⟩,(R u49 Z2609 49),Z3572⟩,⟨⟨Z643,(R Z6805 u88 88),Z643,Z643⟩,⟨(R (R Z1894 u33 33) u38 38),Z7847,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u127 Z2849 127),Z3829⟩,⟨⟨(R u79 Z786 79),(R Z7085 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2145,(R u60 (R Z3094 u28 28) 60),(R (R Z5080 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5365 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z7254 u18 18) u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2364,Z3318⟩,⟨⟨(R u1 Z414 1),Z5849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1536,(R Z7529 u88 88),Z1536,Z1536⟩,(R Z2670 u36 36),Z3632⟩,⟨⟨Z691,(R (R Z6906 u18 18) u82 82),Z691,Z691⟩,(R Z1998 u40 40),(R u104 Z2891 104),Z3880⟩,⟨⟨Z953,(R Z7133 u110 110),Z953,Z953⟩,Z2170,(R u127 Z3165 127),Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5207 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z7198 u18 18) u82 82) u110 110),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2224,Z3218⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5402 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1376,(R (R (R Z7287 u18 18) u82 82) u110 110),Z1376,Z1376⟩,(R u49 Z2510 49),Z3432⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6725,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1645,(R Z7566 u88 88),Z1645,Z1645⟩,(R u113 Z2743 113),Z3706⟩,⟨⟨(R u15 Z728 15),(R Z6956 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u104 (R Z2081 u100 100) 104),Z2965,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5316 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R (R Z7216 u18 18) u82 82),Z1154,Z1154⟩,(R u12 Z2255 12),(R u127 Z3250 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5653 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1471,(R Z7406 u88 88),Z1471,Z1471⟩,(R u49 Z2546 49),Z3506⟩,⟨⟨(R u12 Z569 12),(R (R Z6761 u18 18) u82 82),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7755 u110 110),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u102 Z2796 102),Z3769⟩,⟨⟨(R u79 Z757 79),(R (R Z7042 u18 18) u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2133 u97 97),(R u63 (R u60 Z3024 60) 63),Z4888⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5348 u22 22) u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1199,(R (R (R Z7236 u18 18) u28 28) u82 82),Z1199,Z1199⟩,(R Z2343 u110 110),(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R Z377 u40 40),(R (R Z5770 u36 36) u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1501 26),(R Z7512 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2623 113),Z3579⟩,⟨⟨(R u79 Z648 79),Z6847,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u102 Z1901 102),Z2859,Z3854⟩,⟨⟨(R u79 Z793 79),(R (R Z7091 u88 88) u110 110),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2149,Z3124,(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5369 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1295 26),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u63 (R u15 Z2411 15) 63),Z3324⟩,⟨⟨(R u65 Z437 65),Z5867,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7535 u88 88) u110 110),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z2695 u124 124),Z3639⟩,⟨⟨Z695,(R (R (R Z6913 u18 18) u82 82) u110 110),Z695,Z695⟩,(R u104 Z2006 104),(R Z2907 u88 88),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R Z964 u81 81),Z7162,(R Z964 u81 81),(R Z964 u81 81)⟩,Z2177,Z3185,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5270 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R (R (R Z7203 u18 18) u28 28) u82 82) u88 88),Z1023,Z1023⟩,Z2231,(R Z3226 u110 110)⟩,⟨⟨(R u102 Z282 102),(R (R Z5412 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1389,(R (R Z7291 u18 18) u82 82),Z1389,Z1389⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3445⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6742,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1655,(R (R Z7682 u28 28) u110 110),Z1655,Z1655⟩,Z2753,Z3742⟩,⟨⟨(R u15 Z736 15),(R Z6977 u28 28),(R u15 Z736 15),(R u15 Z736 15)⟩,(R Z2107 u33 33),(R u60 (R u26 Z2981 26) 60),Z4812⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5321 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R (R (R Z7223 u18 18) u82 82) u110 110),Z1174,Z1174⟩,(R (R Z2289 u100 100) u124 124),(R u127 Z3256 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5711 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1481,Z7478,Z1481,Z1481⟩,(R u113 Z2569 113),Z3536⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z6787,(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨Z1808,Z7762,Z1808,Z1808⟩,(R u63 Z2815 63),Z3799⟩,⟨⟨(R u15 Z761 15),(R (R Z7048 u18 18) u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2137,(R u127 Z3057 127),(R (R Z5057 u22 22) u86 86)⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),Z179,Z179⟩,⟨(R Z1203 u22 22),(R (R (R Z7244 u18 18) u82 82) u110 110),(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2349,(R u127 Z3292 127)⟩,⟨⟨(R u104 Z383 104),(R (R Z5779 u36 36) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1507 26),(R Z7520 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2634 113),Z3613⟩,⟨⟨(R u79 Z659 79),(R Z6887 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u104 (R u102 Z1953 102) 104),Z2872,Z3862⟩,⟨⟨(R Z938 u17 17),(R Z7108 u28 28),(R Z938 u17 17),(R Z938 u17 17)⟩,Z2153,(R u63 Z3140 63),(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R Z7267 u18 18) u82 82),(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,(R u127 (R u79 Z2443 79) 127),Z3351⟩,⟨⟨(R u65 Z447 65),(R (R (R Z6186 u18 18) u28 28) u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7545 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2699 u100 100) u124 124),Z3649⟩,⟨⟨Z705,(R Z6918 u88 88),Z705,Z705⟩,(R u104 Z2013 104),(R u49 Z2927 49),(R (R Z4768 u22 22) u86 86)⟩,⟨⟨(R Z969 u81 81),(R Z7169 u110 110),(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2184 u110 110),Z3195,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5197 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R (R Z7183 u18 18) u82 82),Z989,Z989⟩,Z2189,Z3201⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,(R (R (R Z7279 u18 18) u82 82) u110 110),Z1356,Z1356⟩,(R Z2476 u40 40),Z3375⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6447,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7558 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2719 49),Z3680⟩,⟨⟨Z718,(R (R Z6947 u28 28) u88 88),Z718,Z718⟩,(R u104 (R u102 Z2060 102) 104),(R u113 Z2947 113),(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5276 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z7209 u18 18) u82 82) u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2241,(R u63 Z3235 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5469 u36 36) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z7373 u110 110),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u113 Z2531 113),Z3460⟩,⟨⟨(R u15 Z531 15),(R (R (R Z6752 u18 18) u28 28) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z7693 u110 110),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R (R Z2779 u22 22) u38 38),Z3759⟩,⟨⟨(R u79 Z745 79),(R Z7012 u110 110),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2115,(R (R Z3013 u90 90) u124 124),Z4858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5340 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R (R Z7228 u18 18) u28 28) u82 82),Z1181,Z1181⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),(R u127 Z3263 127)⟩,⟨⟨Z356,Z5733,Z356,Z356⟩,⟨Z1493,(R (R Z7504 u28 28) u88 88),Z1493,Z1493⟩,(R Z2593 u82 82),Z3563⟩,⟨⟨(R u15 Z621 15),(R (R Z6802 u88 88) u110 110),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7843 u110 110),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u127 Z2841 127),Z3817⟩,⟨⟨(R u15 Z766 15),(R Z7068 u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2142,(R u60 Z3079 60),(R (R Z5076 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5360 u22 22) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1274,(R (R Z7251 u18 18) u82 82),Z1274,Z1274⟩,Z2358,(R u127 Z3300 127)⟩,⟨⟨(R u104 Z397 104),Z5843,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1519 26),(R Z7526 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u60 Z2652 60),Z3618⟩,⟨⟨Z688,Z6899,Z688,Z688⟩,(R u104 (R u102 Z1966 102) 104),(R Z2884 u40 40),Z3874⟩,⟨⟨Z950,Z7126,Z950,Z950⟩,Z2164,(R u127 Z3162 127),(R (R Z5153 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5203 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R (R Z7187 u18 18) u82 82),Z1016,Z1016⟩,Z2218,Z3212⟩,⟨⟨(R Z269 u38 38),(R (R Z5398 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1370,(R (R Z7284 u18 18) u82 82),Z1370,Z1370⟩,(R u104 Z2497 104),Z3394⟩,⟨⟨(R u26 Z478 26),Z6716,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1630,(R (R Z7562 u88 88) u110 110),Z1630,Z1630⟩,(R u113 Z2733 113),Z3697⟩,⟨⟨(R Z722 u110 110),(R Z6953 u88 88),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u104 (R u102 Z2070 102) 104),(R u113 Z2956 113),(R (R Z4792 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u81 81),(R (R (R Z7213 u18 18) u82 82) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u12 Z2249 12),(R u63 Z3247 63)⟩,⟨⟨(R u15 Z320 15),Z5507,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z7401 u88 88),Z1447,Z1447⟩,(R u49 Z2542 49),Z3498⟩,⟨⟨(R u79 Z556 79),(R (R Z6758 u18 18) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1755 102),(R Z7728 u110 110),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2790,Z3763⟩,⟨⟨(R u79 Z750 79),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2128,(R (R Z3017 u90 90) u124 124),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5345 u22 22) u86 86),Z139,Z139⟩,⟨Z1190,(R (R (R Z7233 u18 18) u28 28) u82 82),Z1190,Z1190⟩,Z2340,(R u63 Z3268 63)⟩,⟨⟨Z374,(R (R Z5761 u36 36) u100 100),Z374,Z374⟩,⟨Z1497,(R (R Z7509 u28 28) u88 88),Z1497,Z1497⟩,(R u49 Z2610 49),Z3574⟩,⟨⟨(R u79 Z645 79),(R Z6824 u28 28),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1896 u33 33) u38 38),(R u127 Z2850 127),Z3830⟩,⟨⟨(R u79 Z787 79),(R Z7087 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2146,(R u60 (R Z3095 u28 28) 60),(R (R Z5081 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5366 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7255 u18 18) u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2367,Z3319⟩,⟨⟨(R u1 Z415 1),Z5857,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1542,(R Z7530 u88 88),Z1542,Z1542⟩,Z2680,Z3633⟩,⟨⟨Z692,(R (R Z6907 u18 18) u82 82),Z692,Z692⟩,(R Z2001 u40 40),(R u104 Z2897 104),Z3881⟩,⟨⟨Z960,Z7136,Z960,Z960⟩,Z2171,(R u127 Z3166 127),Z5174⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5258 u36 36) u100 100),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1020 u82 82),(R (R Z7199 u18 18) u82 82),(R Z1020 u82 82),(R Z1020 u82 82)⟩,Z2225,Z3221⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5405 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1381,(R (R (R Z7288 u18 18) u82 82) u110 110),Z1381,Z1381⟩,(R u49 Z2511 49),Z3433⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6727 u110 110),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1648,(R (R Z7639 u28 28) u110 110),Z1648,Z1648⟩,(R u113 Z2744 113),Z3710⟩,⟨⟨(R u15 Z729 15),(R Z6957 u88 88),(R u15 Z729 15),(R u15 Z729 15)⟩,Z2083,(R u60 Z2966 60),(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z7217 u18 18) u82 82),Z1167,Z1167⟩,(R u60 (R u12 Z2258 12) 60),(R u127 Z3252 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5668 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1478,(R (R Z7407 u88 88) u110 110),Z1478,Z1478⟩,(R u49 Z2547 49),Z3517⟩,⟨⟨(R u12 Z580 12),(R (R Z6762 u18 18) u82 82),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1765,Z7758,Z1765,Z1765⟩,(R Z2801 u86 86),Z3771⟩,⟨⟨Z758,(R (R Z7043 u18 18) u82 82),Z758,Z758⟩,(R Z2134 u97 97),(R u63 (R u60 Z3025 60) 63),Z4890⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5349 u22 22) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1200,(R (R (R Z7237 u18 18) u28 28) u82 82),Z1200,Z1200⟩,(R Z2344 u110 110),(R u63 Z3272 63)⟩,⟨⟨(R Z378 u40 40),(R (R Z5771 u36 36) u100 100),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1503,(R Z7517 u88 88),Z1503,Z1503⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨(R u79 Z656 79),Z6873,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u102 Z1906 102),Z2860,Z3858⟩,⟨⟨(R u79 Z794 79),(R Z7093 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2150,(R u63 Z3125 63),(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5370 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1298 26),(R (R Z7262 u18 18) u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3325⟩,⟨⟨(R u65 Z440 65),Z5870,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7541 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R Z2696 u100 100),Z3641⟩,⟨⟨Z697,(R (R Z6914 u18 18) u82 82),Z697,Z697⟩,(R u104 Z2007 104),(R u49 Z2917 49),Z4757⟩,⟨⟨(R Z965 u81 81),(R Z7163 u110 110),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2178,Z3190,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5271 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z7204 u18 18) u82 82) u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2236,(R Z3227 u110 110)⟩,⟨⟨Z284,(R (R Z5414 u22 22) u86 86),Z284,Z284⟩,⟨Z1390,(R (R Z7292 u18 18) u82 82),Z1390,Z1390⟩,(R u113 Z2525 113),Z3451⟩,⟨⟨Z512,(R Z6744 u110 110),Z512,Z512⟩,⟨(R Z1656 u88 88),(R (R Z7683 u28 28) u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2755,Z3745⟩,⟨⟨(R u15 Z741 15),(R (R Z6978 u28 28) u110 110),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2108 u33 33),(R u26 Z2984 26),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5322 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),(R (R Z7224 u18 18) u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R (R Z2290 u76 76) u100 100),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5712 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,(R (R Z7489 u28 28) u88 88),Z1482,Z1482⟩,(R u113 Z2570 113),Z3545⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z6794 u28 28) u88 88),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1809,(R Z7765 u110 110),Z1809,Z1809⟩,(R u63 Z2826 63),Z3810⟩,⟨⟨(R u15 Z762 15),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2138,(R u127 Z3061 127),(R (R Z5063 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5355 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),(R (R Z7245 u18 18) u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2351,(R u127 Z3293 127)⟩,⟨⟨(R u104 Z386 104),(R (R Z5782 u36 36) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1510,(R Z7521 u88 88),Z1510,Z1510⟩,(R u113 Z2635 113),Z3614⟩,⟨⟨(R u79 Z660 79),(R Z6889 u28 28),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u104 (R u102 Z1954 102) 104),Z2874,Z3863⟩,⟨⟨(R Z940 u17 17),(R Z7113 u28 28),(R Z940 u17 17),(R Z940 u17 17)⟩,Z2154,(R u127 Z3151 127),Z5141⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1311 26) u28 28),(R (R (R Z7268 u18 18) u82 82) u110 110),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,(R u127 (R u79 Z2446 79) 127),Z3352⟩,⟨⟨(R u65 Z449 65),(R (R Z6216 u18 18) u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7552 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2700,Z3661⟩,⟨⟨Z708,Z6926,Z708,Z708⟩,Z2015,(R u49 Z2932 49),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z970,(R (R (R Z7174 u18 18) u82 82) u88 88),Z970,Z970⟩,(R Z2185 u110 110),Z3196,Z5191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1004,(R (R (R Z7184 u18 18) u82 82) u110 110),Z1004,Z1004⟩,Z2191,Z3203⟩,⟨⟨Z244,(R (R Z5393 u22 22) u86 86),Z244,Z244⟩,⟨(R Z1364 u28 28),(R (R Z7281 u18 18) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2477,Z3378⟩,⟨⟨(R u12 Z472 12),Z6713,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1606,(R Z7559 u88 88),Z1606,Z1606⟩,(R u113 Z2727 113),Z3684⟩,⟨⟨(R Z719 u110 110),(R Z6948 u88 88),(R Z719 u110 110),(R Z719 u110 110)⟩,(R u104 Z2064 104),(R u113 Z2952 113),(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5285,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z7210 u18 18) u82 82) u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2242,(R u63 Z3237 63)⟩,⟨⟨Z300,(R (R Z5472 u36 36) u100 100),Z300,Z300⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z7387,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u113 Z2534 113),Z3463⟩,⟨⟨(R u79 Z550 79),(R (R Z6753 u18 18) u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7696,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z2781,Z3760⟩,⟨⟨(R u79 Z747 79),Z7026,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2116,(R (R Z3014 u90 90) u124 124),(R (R Z4861 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5341 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R (R (R Z7229 u18 18) u28 28) u82 82),Z1187,Z1187⟩,Z2295,Z3264⟩,⟨⟨Z359,Z5740,Z359,Z359⟩,⟨Z1494,(R (R Z7506 u28 28) u88 88),Z1494,Z1494⟩,(R u49 Z2597 49),Z3564⟩,⟨⟨(R u15 Z622 15),(R Z6803 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),(R Z7844 u110 110),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z2846 127),Z3823⟩,⟨⟨(R u15 Z767 15),(R (R Z7083 u28 28) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2143,(R u60 Z3085 60),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5362 u22 22) u86 86),Z194,Z194⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z7252 u18 18) u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2360,(R Z3316 u124 124)⟩,⟨⟨(R Z400 u88 88),Z5844,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1529,(R (R Z7527 u88 88) u110 110),Z1529,Z1529⟩,(R u60 Z2658 60),Z3619⟩,⟨⟨Z689,(R (R (R Z6903 u18 18) u82 82) u88 88),Z689,Z689⟩,(R (R u102 Z1975 102) u110 110),Z2886,Z3875⟩,⟨⟨Z951,Z7131,Z951,Z951⟩,Z2165,(R u127 Z3163 127),(R (R Z5154 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5204 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z7188 u18 18) u82 82) u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2219,Z3214⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5399 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1371,(R (R Z7285 u18 18) u82 82),Z1371,Z1371⟩,(R u104 Z2498 104),Z3395⟩,⟨⟨Z492,(R Z6717 u88 88),Z492,Z492⟩,⟨(R Z1631 u28 28),(R (R Z7563 u88 88) u110 110),(R Z1631 u28 28),(R Z1631 u28 28)⟩,(R u113 Z2738 113),Z3701⟩,⟨⟨(R Z723 u110 110),(R Z6954 u88 88),(R Z723 u110 110),(R Z723 u110 110)⟩,(R u104 (R u102 Z2071 102) 104),(R u113 Z2958 113),(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5314 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R (R (R Z7214 u18 18) u82 82) u88 88),Z1129,Z1129⟩,(R u60 (R u12 Z2252 12) 60),(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5613 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,(R Z7402 u88 88),Z1452,Z1452⟩,(R u49 Z2543 49),Z3501⟩,⟨⟨(R u79 Z557 79),(R (R Z6759 u18 18) u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1756 102),(R Z7729 u110 110),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u102 Z2791 102),Z3764⟩,⟨⟨(R u79 Z751 79),(R (R Z7040 u18 18) u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2130 u97 97),Z3018,(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5346 u22 22) u86 86),Z141,Z141⟩,⟨Z1191,(R (R (R (R Z7234 u18 18) u28 28) u82 82) u110 110),Z1191,Z1191⟩,Z2341,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R Z375 u40 40),(R (R Z5762 u36 36) u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1499,(R (R Z7510 u28 28) u88 88),Z1499,Z1499⟩,(R u113 Z2621 113),Z3575⟩,⟨⟨(R u79 Z646 79),Z6834,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u102 Z1899 102),(R u127 Z2852 127),Z3831⟩,⟨⟨(R u79 Z788 79),(R Z7089 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2147,(R u60 (R Z3096 u28 28) 60),(R (R Z5083 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5367 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1287 u81 81),(R (R Z7256 u18 18) u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R Z2372 u38 38),Z3320⟩,⟨⟨(R u1 Z426 1),Z5863,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7531 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2686,Z3635⟩,⟨⟨Z693,(R (R Z6911 u18 18) u82 82),Z693,Z693⟩,(R Z2002 u40 40),(R u104 Z2899 104),Z3885⟩,⟨⟨Z961,Z7158,Z961,Z961⟩,Z2172,Z3175,Z5175⟩⟩⟩,⟨⟨⟨⟨Z35,Z5261,Z35,Z35⟩,⟨(R Z1021 u88 88),(R (R Z7200 u18 18) u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2229,(R Z3224 u110 110)⟩,⟨⟨Z275,(R (R Z5408 u22 22) u86 86),Z275,Z275⟩,⟨Z1382,(R (R (R Z7289 u18 18) u82 82) u110 110),Z1382,Z1382⟩,(R u49 Z2514 49),Z3434⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z6731 u18 18) u82 82),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1653 u88 88),(R (R Z7648 u28 28) u110 110),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2745 113),Z3716⟩,⟨⟨(R u15 Z731 15),(R Z6958 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2104 u33 33),(R u60 Z2977 60),(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5319 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1168,(R (R Z7218 u18 18) u82 82),Z1168,Z1168⟩,(R u60 (R u12 Z2261 12) 60),(R u127 Z3253 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5709 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1479,(R Z7408 u88 88),Z1479,Z1479⟩,(R u49 Z2549 49),Z3519⟩,⟨⟨(R u12 Z583 12),(R (R Z6763 u18 18) u82 82),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7759 u110 110),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2806,Z3774⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z7044 u18 18) u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R Z2135 u97 97),(R u63 Z3037 63),Z4891⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5351 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1201,(R (R Z7238 u18 18) u82 82),Z1201,Z1201⟩,(R Z2345 u110 110),(R u63 Z3273 63)⟩,⟨⟨(R Z379 u40 40),(R (R Z5775 u36 36) u100 100),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1504,(R (R Z7518 u88 88) u110 110),Z1504,Z1504⟩,(R u113 Z2632 113),Z3591⟩,⟨⟨(R u79 Z657 79),Z6875,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1923 u97 97),Z2863,Z3860⟩,⟨⟨(R Z810 u76 76),(R Z7094 u88 88),(R Z810 u76 76),(R Z810 u76 76)⟩,Z2151,(R u63 Z3127 63),(R (R Z5117 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5372 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1307 26),(R (R Z7263 u18 18) u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u63 (R u15 Z2421 15) 63),Z3326⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7542 u88 88) u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2697 u100 100) u124 124),Z3642⟩,⟨⟨Z702,(R (R Z6915 u18 18) u82 82),Z702,Z702⟩,(R u104 Z2009 104),(R u49 Z2920 49),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R Z966 u81 81),Z7164,(R Z966 u81 81),(R Z966 u81 81)⟩,Z2182,Z3191,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5272 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z7205 u18 18) u82 82) u88 88),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2237,(R Z3228 u110 110)⟩,⟨⟨(R u102 Z286 102),(R (R Z5416 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1392,(R Z7310 u88 88),Z1392,Z1392⟩,(R u113 Z2526 113),Z3452⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z6748 u18 18) u82 82),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R Z1657 u88 88),(R (R Z7684 u28 28) u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R (R Z2776 u22 22) u38 38),Z3746⟩,⟨⟨(R u79 Z742 79),Z6987,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2110,Z2997,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5323 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),(R (R Z7225 u18 18) u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R (R Z2291 u76 76) u124 124),(R u127 Z3259 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5713 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,(R (R Z7501 u28 28) u88 88),Z1490,Z1490⟩,(R u113 Z2572 113),Z3546⟩,⟨⟨(R (R u12 Z590 12) u28 28),(R Z6796 u88 88),(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7833 u110 110),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z2834 127),Z3813⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z7050 u18 18) u82 82),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2139,(R u127 Z3062 127),Z5066⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5356 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1235,(R (R Z7246 u18 18) u82 82),Z1235,Z1235⟩,Z2352,(R u127 Z3294 127)⟩,⟨⟨Z390,(R (R Z5783 u36 36) u100 100),Z390,Z390⟩,⟨(R u26 Z1512 26),(R Z7522 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2636 113),Z3615⟩,⟨⟨Z669,Z6893,Z669,Z669⟩,(R u102 Z1960 102),Z2877,Z3864⟩,⟨⟨(R Z941 u17 17),(R (R Z7114 u28 28) u110 110),(R Z941 u17 17),(R Z941 u17 17)⟩,Z2155,(R u127 Z3152 127),Z5144⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R Z7269 u18 18) u82 82),(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,(R u127 (R u79 Z2447 79) 127),Z3357⟩,⟨⟨(R u65 Z450 65),(R (R Z6221 u18 18) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7553 u88 88) u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2706 49),Z3663⟩,⟨⟨Z709,Z6931,Z709,Z709⟩,Z2029,(R u113 Z2940 113),Z4777⟩,⟨⟨Z976,(R (R (R Z7176 u18 18) u28 28) u82 82),Z976,Z976⟩,Z2186,Z3197,(R (R Z5193 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26749 ok26749)
