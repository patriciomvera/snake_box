import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 774711505958748292) (lf 8264843985735028801552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436383241) (lf 102260219002932) (lf 5436383241) (lf 5436383241)) (node (lf 68727060930667) (lf 6272631656766815633428) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 756683911430455428) (lf 783715955829489692) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898341) (lf 9298167898639304491024) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206673) (lf 8265123247394833252438) (lf 15101206673) (lf 15101206673)) (node (lf 7986896951) (lf 7305712384087305895972) (lf 7986896951) (lf 7986896951))) (node (node (lf 936828446616682632) (lf 1080958479508570156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579237) (lf 6715398561528040243240) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 12348809272) (lf 66526963769429) (lf 66526963769429)) (node (lf 8658067569) (lf 7969822200036403380274) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 107214866645050) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486385306) (lf 981879282806980652) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 106390194929471084095537184) (lf 6567806576947399835656) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178809) (lf 115461874925636) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 774698304234946576) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832771275) (lf 1080981565829988404) (lf 14832771275) (lf 14832771275)) (node (lf 16175194347) (lf 7231925398996240449556) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460059301) (lf 774704901304713244) (lf 103915460059301) (lf 103915460059301)) (node (lf 1089990970954113218) (lf 9298276029010826690656) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315055288) (lf 7305793448880598712356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 963877534318641198) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1116985074618105896) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 120958225186866) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 981897981551394894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 8855364991469339918380) (lf 103916399599773) (lf 103916399599773)) (node (lf 942115) (lf 8117513223126915891208) (lf 942115) (lf 942115)) (node (lf 3424585) (lf 118760812511306) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 878294295977984016) (lf 10000343173) (lf 10000343173)) (node (lf 3825541129) (lf 9150368766067990708240) (lf 3825541129) (lf 3825541129)) (node (lf 61028197556295) (lf 8855401027962940342330) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181843694) (lf 7305793440084505690132) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537279629) (lf 878304193193394216) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 1080949679992504348) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241853525) (lf 972854491702034444) (lf 6241853525) (lf 6241853525)) (node (lf 2072701) (lf 972867686713983012) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 5637693492) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 8855364989270316662824) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398294557) (lf 14966997074) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375389) (lf 8117513249515194957880) (lf 3375389) (lf 3375389))) (node (node (lf 270359) (lf 136352529055828) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 90169349013516) (lf 1597603) (lf 1597603)) (node (lf 3342675) (lf 990910672525819992) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 963859940119330832) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 7896134284241535614992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223439) (lf 9298167932724164952142) (lf 6510223439) (lf 6510223439)) (node (lf 8389550165) (lf 8117540251321749930004) (lf 8389550165) (lf 8389550165))) (node (node (lf 11745222791) (lf 878297596391964716) (lf 11745222791) (lf 11745222791)) (node (lf 7583637521) (lf 9298167905236374257692) (lf 7583637521) (lf 7583637521)) (node (lf 119311441748119) (lf 972867685841567780) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007727) (lf 801734199408476202) (lf 1007727) (lf 1007727))) (node (node (lf 14564139159) (lf 138551552344116) (lf 14564139159) (lf 14564139159)) (node (lf 2039993) (lf 9298167911833444024360) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 7231790284410349322248) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 115461338054716) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 1080987066810892384) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 9297996778346138517550) (lf 5302181895) (lf 5302181895)) (node (lf 16577781959) (lf 7969840193544191967244) (lf 16577781959) (lf 16577781959)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 6420223621556246741008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061658411016) (lf 113255335444532) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 68726792429613) (lf 7231862348601457147924) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 6346436651858344083484) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 97867541135396) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1116999921515298860) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 8264925063722461151272) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930391) (lf 12617244732) (lf 136904298930391) (lf 136904298930391)) (node (lf 8657969249) (lf 7969840214434912895026) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 981891933633462330) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 1135001672419278892) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474265) (lf 7231925392399170682888) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506491) (lf 13154222148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 774698306382430224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722061) (lf 1117012562409111604) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 7969795161945964691476) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846771849111306380) (lf 8264916049926136627228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929206034056095482002) (lf 882780300131205128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 7969885242734605287460) (lf 2056315) (lf 2056315))) (node (node (lf 46731190509587) (lf 1080971124630487086) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258007) (lf 8855256902879259574312) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 945866978798223434) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 103366441533496) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 1080977173353726030) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091053) (lf 1008900880974118956) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 6567707499954620760076) (lf 1990885) (lf 1990885)) (node (lf 3244363) (lf 115462680232016) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 79168327147536) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 927820693310439440) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300559) (lf 981897974504915022) (lf 114912858300559) (lf 114912858300559)) (node (lf 17181843664) (lf 107762072190996) (lf 17181843664) (lf 17181843664))) (node (node (lf 11611119757) (lf 963877533915988008) (lf 11611119757) (lf 11611119757)) (node (lf 130853629149326) (lf 9150404801462079504412) (lf 130853629149326) (lf 130853629149326)) (node (lf 6241820741) (lf 76973062479884) (lf 6241820741) (lf 6241820741)) (node (lf 8389369917) (lf 97867675353126) (lf 8389369917) (lf 8389369917))) (node (node (lf 1499287) (lf 119859854393396) (lf 1499287) (lf 1499287)) (node (lf 66524279136309) (lf 1008898681950863400) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 14967046232) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359007) (lf 12348915768) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 1008923977362178134) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 819750793317351470) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 6567806579146423091212) (lf 7315693637) (lf 7315693637)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 981863889644453904) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412305) (lf 1080981565829988436) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389599285) (lf 6567788577942053109796) (lf 8389599285) (lf 8389599285))) (node (node (lf 1187857) (lf 878301994438541356) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 774711498374479912) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 14966620196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105591) (lf 107763548586026) (lf 2105591) (lf 2105591))) (node (node (lf 14564139145) (lf 100066497560630) (lf 14564139145) (lf 14564139145)) (node (lf 94902964506261946789871642) (lf 783720896652492844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 6272631650169745866760) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 120958896275516) (lf 3244331) (lf 3244331))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 1116988373153251374) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 7600815242275805528080) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 1135020364117164084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 7969732111551181389844) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 11476787339) (lf 11476787339)) (node (lf 7315234853) (lf 756690504942682140) (lf 7315234853) (lf 7315234853)) (node (lf 63228026216531) (lf 9298239994716249522262) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 7674674287159932289060) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 107214061076526) (lf 10134659219) (lf 10134659219)) (node (lf 4094107701) (lf 819747494782468136) (lf 4094107701) (lf 4094107701)) (node (lf 136354476007638) (lf 945863680263340100) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105597) (lf 107764085456946) (lf 2105597) (lf 2105597))) (node (node (lf 14698111115) (lf 1116999922454822970) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 8855256905078282829868) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564942040) (lf 103363220307976) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 8117513257211776352326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 95668450910254) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 9150359758868735950864) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832672909) (lf 1135030259721961524) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 7674674278363839266836) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 878296496611885096) (lf 9731940491) (lf 9731940491)) (node (lf 846771849111306380) (lf 783712100559470620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369429) (lf 14966390792) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255135803) (lf 7969930278730879074340) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 1135014320159031342) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 7896044225443127574568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 14966931530) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 107764488110136) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730843) (lf 117658683621460) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 8265105209906579554348) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 6272631652368769122316) (lf 1990887) (lf 1990887)) (node (lf 3359055) (lf 990906274479308880) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 819744752043212816) (lf 13221798021) (lf 13221798021)) (node (lf 92919873962120) (lf 1080943082922737680) (lf 92919873962120) (lf 92919873962120)) (node (lf 113813078204559) (lf 8043744299713359953998) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 7969903248337021779988) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 1080956280485314600) (lf 5301739535) (lf 5301739535)) (node (lf 3154485265) (lf 1008892084881096732) (lf 3154485265) (lf 3154485265)) (node (lf 1761367) (lf 972858889748545556) (lf 1761367) (lf 1761367)) (node (lf 140754468946140) (lf 108862791794726) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159239) (lf 131952334995508) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058262892584) (lf 8265105207707556298792) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 12839492372788973043740) (lf 120953527591004) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3178789) (lf 108864268189756) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 1135024764781297750) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 963865983540690990) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 6789203536828359393292) (lf 6778560549) (lf 6778560549)) (lf 3490139))) (node (node (node (lf 2751537157) (lf 1116982327450206224) (lf 2751537157) (lf 2751537157)) (node (lf 8633913991695816810658) (lf 1134986279256752144) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965201) (lf 1117012562409111636) (lf 7583965201) (lf 7583965201)) (node (lf 8389304373) (lf 6936741473815424745508) (lf 8389304373) (lf 8389304373))) (node (node (lf 5435957261) (lf 94568939421740) (lf 5435957261) (lf 5435957261)) (node (lf 102816619585683) (lf 774711500521963560) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 882798991828877354) (lf 1777753) (lf 1777753)) (node (lf 2056431) (lf 936842188229836842) (lf 2056431) (lf 2056431))) (node (node (lf 118759605059720) (lf 1008913531129298998) (lf 118759605059720) (lf 118759605059720)) (node (lf 103916399648939) (lf 8855220876281263800364) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 7305649318299359805448) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 108864805060676) (lf 3211569) (lf 3211569))) (node (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 9298167915131978907694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 114358605185036) (lf 8255266891) (lf 8255266891)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 8855193839290336739344) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 131948912214068) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 93468420816916) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 8855193845887406506012) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 9298167939321234718810) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8120901689) (lf 7674692301558441803812) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 963862685005807656) (lf 33538661720085) (lf 33538661720085)) (node (lf 104575551798932480008470554) (lf 13154115652) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17248952545) (lf 8117477217419641045042) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 113262784577614) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900734476825231388) (lf 8855274919476792344620) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 876645) (lf 107761266884616) (lf 876645) (lf 876645)) (node (lf 3293509) (lf 13288439878) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 136352529055779) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 7600842263873569800208) (lf 31338833174537) (lf 31338833174537)) (node (lf 120959836651660) (lf 1116992771199762486) (lf 120959836651660) (lf 120959836651660)) (node (lf 8657969261) (lf 7748479269057321205780) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321394720901) (lf 92363473453096) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468879) (lf 819740897712701468) (lf 3154468879) (lf 3154468879)) (node (lf 5704933445) (lf 846753702135431180) (lf 5704933445) (lf 5704933445)) (node (lf 16846315707) (lf 7969939285930133831716) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156100) (lf 107214866432052) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 100617327796375) (lf 9297996775047603634216) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 14966980688) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227925) (lf 7748569360841078079544) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 123156241842260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17181409464) (lf 9150566939844758159404) (lf 17181409464) (lf 17181409464)) (node (lf 1925315) (lf 7231862344203410636812) (lf 1925315) (lf 1925315)) (node (lf 3490127) (lf 972892975481421906) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 837748701165731856) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 9298122896727891165262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 114359142055956) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 1116999921246863400) (lf 11745239183) (lf 11745239183)) (node (lf 7583686673) (lf 8265123215508996046876) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 81371108990996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468700348) (lf 118758396592166) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 12416376981) (lf 136350381572148) (lf 12416376981) (lf 12416376981)) (node (lf 12416639145) (lf 8855419032465845207080) (lf 12416639145) (lf 12416639145)) (node (lf 123709890977949) (lf 6567671468958578475016) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309861) (lf 111063291478076) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 1135002771930906670) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798663) (lf 7748461250260765179916) (lf 7986798663) (lf 7986798663)) (lf 3277149))) (node (node (node (lf 11342520455) (lf 756694358065217564) (lf 11342520455) (lf 11342520455)) (node (lf 1417261) (lf 8265123208911926280208) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 1135030259721961556) (lf 14027448465) (lf 14027448465)) (node (lf 8121147507) (lf 765702103854563364) (lf 8121147507) (lf 8121147507))) (node (node (lf 114908697059469) (lf 981879287706239020) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376620322978) (lf 8855211866882985787432) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288983) (lf 14966734898) (lf 6510288983) (lf 6510288983)) (node (lf 1958111) (lf 11409391658) (lf 1958111) (lf 1958111))) (node (node (lf 1946378251) (lf 1135014320695902262) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393243) (lf 837764092583641132) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7969930296323065118788) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414891845003001860) (lf 6420169578360718196752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352519) (lf 837769590141796404) (lf 5973352519) (lf 5973352519)) (node (lf 16846250187) (lf 118756651761676) (lf 16846250187) (lf 16846250187)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1026915284316102818) (lf 9150287701274697891856) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973254153) (lf 1080966172666970164) (lf 5973254153) (lf 5973254153)) (node (lf 68726792478765) (lf 6567779561946705330196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 878297595318222876) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 9150666003643397701648) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 8855419057754612645974) (lf 16174948497) (lf 16174948497)) (node (lf 7986798647) (lf 7674647265562168016932) (lf 7986798647) (lf 7986798647))) (node (node (lf 114358941237388) (lf 1080958476085649452) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825639475) (lf 7600842277067709333544) (lf 3825639475) (lf 3825639475)) (node (lf 8120901717) (lf 101162318291000) (lf 8120901717) (lf 8120901717)) (node (lf 8658067553) (lf 101167015591986) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 963872585778118714) (lf 10537361555) (lf 10537361555)) (node (lf 1126002723126591642) (lf 1008900880973856812) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106390194929471084095471648) (lf 93467615510536) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277113) (lf 8117540277710028996676) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 6715389541134645952528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415693) (lf 1117010363385823284) (lf 14027415693) (lf 14027415693)) (node (lf 16175194343) (lf 7305712375291212873748) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 1080971123422527516) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 6715389547731715719196) (lf 95119232770189) (lf 95119232770189)) (node (lf 981902380672499858) (lf 9298276037806919712880) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905708208312) (lf 7748515306650433257508) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7748434236364146507923) (lf 981891932828155950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1134999473396023336) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 13288333382) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 11946262578) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 1008919577168183374) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 9150512896649229615148) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457353) (lf 13556875338) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 774708755769425936) (lf 11074084997) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 9297942718657935556624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100949364644900102929465358) (lf 9150566947541339553850) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175186128) (lf 7748515297854340235284) (lf 16175186128) (lf 16175186128))) (node (node (lf 11611021453) (lf 927833893154439208) (lf 11611021453) (lf 11611021453)) (node (lf 131403384938639) (lf 1116978477548339228) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385285) (lf 990868890211549196) (lf 5973385285) (lf 5973385285)) (node (lf 8389615725) (lf 120957285662756) (lf 8389615725) (lf 8389615725))) (node (node (lf 5838921751) (lf 13086916660) (lf 5838921751) (lf 5838921751)) (node (lf 1107986125593821334) (lf 9150512894450206359592) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 115455969452114) (lf 68725718605853) (lf 68725718605853)) (node (lf 3391773) (lf 115461069619256) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 138549404860500) (lf 221207) (lf 221207)) (node (lf 565315) (lf 9150666019036560490540) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 738667311950757900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359063) (lf 14496399448) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 8265069165716397735952) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 8389550133) (lf 118757188632596) (lf 8389550133) (lf 8389550133))) (node (node (lf 13892706439) (lf 94568939159596) (lf 13892706439) (lf 13892706439)) (node (lf 1369119578441187344) (lf 9150666010240467468316) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 135804250415303) (lf 990882084351082532) (lf 135804250415303) (lf 135804250415303)) (node (lf 974959) (lf 101166478721066) (lf 974959) (lf 974959))) (node (node (lf 12416360585) (lf 837769597188259894) (lf 12416360585) (lf 12416360585)) (node (lf 16711622825) (lf 9150666016837537234984) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 7748299118475156291592) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 8117540273311982485564) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 9298086850338686091310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 103363488743436) (lf 16577781927) (lf 16577781927)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 756683905725431824) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1008919572671742004) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 7305649324896429572116) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 837759151358033948) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 6420223628153316507676) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 9150593984532266614870) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 801730900873592868) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1135001675037114412) (lf 3422724115) (lf 3422724115)) (node (lf 3557187621) (lf 8855220874082240544808) (lf 3557187621) (lf 3557187621)) (node (lf 15101272279) (lf 14966816828) (lf 15101272279) (lf 15101272279)) (node (lf 17249050873) (lf 103366038880306) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 819749695819005996) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345441489) (lf 97865662087176) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 8117504250012521594950) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7895981161854204739600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 1135026961187029044) (lf 14832771269) (lf 14832771269)) (node (lf 16040943791) (lf 97866467393556) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605188) (lf 1134996726765027356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103365704237220) (lf 8855211860285916020764) (lf 103365704237220) (lf 103365704237220)) (node (lf 51133264076883) (lf 945830694914506760) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615707) (lf 108862657576996) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004465157) (lf 1116988376039227438) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 9150404808059149271080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 972888576562495562) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7674728341350577111096) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091037) (lf 1080958476085788716) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 7231790286609372577804) (lf 1876163) (lf 1876163)) (node (lf 3260747) (lf 8117540284307098763344) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 89619861766160) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 79170474770448) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 1008919572671791182) (lf 131405666967751) (lf 131405666967751)) (node (lf 942163) (lf 7969885233938512265236) (lf 942163) (lf 942163))) (node (node (lf 6346382602072256233604) (lf 981891932425502760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130853629116558) (lf 9150422815860589019164) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995510293) (lf 882786897200971796) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672121417788) (lf 101166210285606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1761431) (lf 123156241842228) (lf 1761431) (lf 1761431)) (node (lf 66524279136297) (lf 1080956277062533160) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 118754504335448) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408159) (lf 7305793462074738245692) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 1080981569252753494) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 837765192095268910) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 6936741460621285212172) (lf 7315693605) (lf 7315693605)) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1008885487811330064) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 1117010363385823316) (lf 62127843434513) (lf 62127843434513)) (node (lf 8120999989) (lf 7305658340891777351716) (lf 8120999989) (lf 8120999989))) (node (node (lf 1140973581) (lf 837764099630121004) (lf 1140973581) (lf 1140973581)) (node (lf 63225878470707) (lf 6715389554328785485864) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571222) (lf 90167202013220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105583) (lf 108863060230186) (lf 2105583) (lf 2105583))) (node (node (lf 101165137297544) (lf 107214598209590) (lf 101165137297544) (lf 101165137297544)) (node (lf 94905178124558541550665770) (lf 783720898799976492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 6567779555349635563528) (lf 778331) (lf 778331)) (node (lf 3309867) (lf 12617351228) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 1117024659922944112) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 1135002771931168814) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 882782500026875916) (lf 7315742795) (lf 7315742795)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 756683907872915472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 117653516222516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 8117306064141126238228) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 89620667334684) (lf 13624270987) (lf 13624270987)) (node (lf 4094009357) (lf 7895963154052764991516) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222141603906) (lf 9298276023513268551766) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 7969822192339821985828) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 819750800632234030) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 837761893560385576) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 972885278027612228) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 7748524321546269409330) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 9150404810258172526636) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 7748515291257270468616) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 115462009143366) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 10939293748) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 9297933711458680799248) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960239354052) (lf 1117024657037197364) (lf 120960239354052) (lf 120960239354052)) (node (lf 8855513644349823500462) (lf 8117396136133673811988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 783718705078321192) (lf 95118293049483) (lf 95118293049483)) (node (lf 103365704188044) (lf 783712102706954268) (lf 103365704188044) (lf 103365704188044)) (node (lf 51132995625029) (lf 666609717040283660) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 8117504231320823922724) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645553156114) (lf 100059182432291) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107957927) (lf 8264979106917989695528) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 111057922941002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 108863999754296) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 117660831105108) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 8855401020266358947884) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 6567779557548658819084) (lf 1892547) (lf 1892547)) (node (lf 3408207) (lf 13959528528) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7231862348606289805445) (lf 878301992559493136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 1116971880478572560) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532684431) (lf 8265105228598277226574) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 111060607123476) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 1080971124227833896) (lf 5301985295) (lf 5301985295)) (node (lf 7583686701) (lf 1116978477548601372) (lf 7583686701) (lf 7583686701)) (node (lf 48934106587207) (lf 990873288258060308) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468946108) (lf 111061815083046) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14429642887) (lf 131948912074804) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 8855401018067335692328) (lf 12416639145) (lf 12416639145)) (node (lf 12839492374438441811996) (lf 884831) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3195173) (lf 7674755365147364638780) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 1135024766928781398) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 1008901980485484590) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7305712370893166362636) (lf 15369543845) (lf 15369543845)) (lf 3539291))) (node (node (node (lf 2751602697) (lf 1116999919636250640) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 8043744265628499492880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 1135026961187029076) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918085474065219636) (lf 7674611236765148987428) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 5435957257) (lf 107213927120940) (lf 5435957257) (lf 5435957257)) (node (lf 133603213631667) (lf 7895981175048344272936) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348821) (lf 11409285162) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056415) (lf 8117540263416377835562) (lf 2056415) (lf 2056415))) (node (node (lf 118759605043336) (lf 1080971125167358006) (lf 118759605043336) (lf 118759605043336)) (node (lf 103916399648923) (lf 9150368781461153497132) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 7969732104954111623176) (lf 1827035) (lf 1827035)) (node (lf 3244337) (lf 7969903274725300846660) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 1135043458626453624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399685) (lf 9150666020136072118318) (lf 5436399685) (lf 5436399685)) (node (lf 7181262891) (lf 936825695555420172) (lf 7181262891) (lf 7181262891)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 9150341744470226436112) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 136347495596084) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 765693307761541140) (lf 7449927759) (lf 7449927759))) (node (node (lf 7453250302387237781643) (lf 981874339434151964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 9150341751067296202780) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361377491) (lf 9298239996915272777818) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259286072) (lf 7969840206738331500580) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 981877083783725096) (lf 4094074917) (lf 4094074917)) (node (lf 104576584825608357357961242) (lf 14966882372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 114361155321906) (lf 2105585) (lf 2105585))) (node (node (lf 51129237020685) (lf 963883580894396494) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107373) (lf 9150422824656682041388) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 108860778528776) (lf 942181) (lf 942181)) (node (lf 3342661) (lf 8117504252211544850506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 4630683653) (lf 4630683653)) (node (lf 3825541157) (lf 783705505637187600) (lf 3825541157) (lf 3825541157)) (node (lf 120960239304844) (lf 8265105215404137693238) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584194641) (lf 7969840197942238478356) (lf 7584194641) (lf 7584194641))) (node (node (lf 95117487743109) (lf 107213658423336) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 85767544537116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 882782499154460684) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 8117513238520078680100) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312403) (lf 113260637044788) (lf 10537312403) (lf 10537312403)) (node (lf 828762948696850582) (lf 927833887852838952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057755) (lf 972892974609006674) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277077) (lf 7969930289725995352120) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 123158389325908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181409464) (lf 9298140892434703007788) (lf 17181409464) (lf 17181409464)) (node (lf 1925283) (lf 7305649320498383061004) (lf 1925283) (lf 1925283)) (node (lf 3162451) (lf 120960372670546) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 927848735286345744) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 7896044212248988041232) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125265038) (lf 8265123242996786741326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 7969939277134040809492) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 1134999476013858856) (lf 13892722831) (lf 13892722831)) (node (lf 3020234769) (lf 8855419025868775440412) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038939215052822) (lf 882795693293994020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056891) (lf 120957419880486) (lf 1056891) (lf 1056891))) (node (node (lf 14563860629) (lf 136347495456820) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 9150566937645734903848) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 76974940848136) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 114361826410556) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 101164465455116) (lf 6912794663) (lf 6912794663)) (lf 3293533))) (node (node (node (lf 9731907717) (lf 878294296783290396) (lf 9731907717) (lf 9731907717)) (node (lf 3020251173) (lf 9298140877041540218896) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353743) (lf 1117024657037197396) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 6789203550022498926628) (lf 8121147495) (lf 8121147495))) (node (node (lf 114908697059465) (lf 1008900885470511148) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 9150359772062875484200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 882806688410271800) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058960071049438) (lf 6936804531906789441586) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 927836086473228332) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 7969741112153366380552) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424567) (lf 114362363281476) (lf 3424567) (lf 3424567))) (node (node (lf 88255274414894044026257412) (lf 702640710196887568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436399625) (lf 1008906378532012084) (lf 5436399625) (lf 5436399625)) (node (lf 16846250155) (lf 972854492574449676) (lf 16846250155) (lf 16846250155)) (lf 3309933))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 9297861653864642740240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352457) (lf 1116994970222805044) (lf 5973352457) (lf 5973352457)) (node (lf 68727060930661) (lf 6789140490831622602772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 107212853116956) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964965) (lf 9298239956233342550032) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 9150566962934502342742) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 7748434241857140441124) (lf 7986667575) (lf 7986667575))) (node (node (lf 114358941237384) (lf 1080971124496269356) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538661834773) (lf 783718699776720936) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967257) (lf 882808887433527356) (lf 8120967257) (lf 8120967257)) (node (lf 8658034801) (lf 828760195219259442) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 1080958476085526572) (lf 1548349) (lf 1548349)) (node (lf 106390194929471083827036192) (lf 765686710691774472) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3359035) (lf 118760409858116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 6862963493724590800912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832722117) (lf 1135024762163740724) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 7674647256766074994708) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 1116978477548199964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 774704903452196892) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089988771729391762) (lf 1826879) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315055288) (lf 7969876235535350530084) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 6863008542915004121128) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733373595) (lf 14966898758) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 7674692312553558081592) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 1008919579315667022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 963864884029325356) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 120955406614536) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 7969939310119389642832) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 878296495001272336) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 819734300642934800) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 9150666026733141884986) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541456) (lf 7969876226739257507860) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10537246853) (lf 927848736896958504) (lf 10537246853) (lf 10537246853)) (node (lf 96218677297294) (lf 1134992876326256668) (lf 96218677297294) (lf 96218677297294)) (node (lf 48933972254741) (lf 9396019212) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389501021) (lf 11006738468) (lf 8389501021) (lf 8389501021))) (node (node (lf 1237139) (lf 117658683621428) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 963862685006069800) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 990910671653404760) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490077) (lf 118759604551736) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 138551552344148) (lf 221199) (lf 221199)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 14764834908) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 981874338628845584) (lf 11208417415) (lf 11208417415)) (node (lf 96218878664843) (lf 8855364976076177129488) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 981902372551442516) (lf 5436465169) (lf 5436465169)) (node (lf 8389599333) (lf 120956211920916) (lf 8389599333) (lf 8389599333))) (node (node (lf 13892968591) (lf 107213926858796) (lf 13892968591) (lf 13892968591)) (node (lf 11216124825265393434640) (lf 9298239962830412316700) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311441649815) (lf 1004423674189283364) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138689183988937637950) (lf 103365502009386) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14563844233) (lf 927841589735833654) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 9298239969427482083368) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 7969660047360073564168) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162411) (lf 118759872987196) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 1008901980485746734) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 846753703007846412) (lf 15503777959) (lf 15503777959)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 6715371526736136437776) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 1080977167783411764) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 7674584206371291693076) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 11476770955) (lf 11476770955)) (node (lf 4094009381) (lf 756690502795198492) (lf 4094009381) (lf 4094009381)) (node (lf 63228026200147) (lf 9298167937122211463254) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880247) (lf 6936804524210208047140) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1135014320024813612) (lf 5570207763) (lf 5570207763)) (node (lf 3557187605) (lf 9150368779262130241576) (lf 3557187605) (lf 3557187605)) (node (lf 16711885015) (lf 103361341546556) (lf 16711885015) (lf 16711885015)) (node (lf 17249050865) (lf 7305793456577180106802) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 7896026213243641315372) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005191888) (lf 801715507710803976) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277117) (lf 114362497499206) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 89619861889040) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 14027366541) (lf 1080987063388209204) (lf 14027366541) (lf 14027366541)) (node (lf 16040911055) (lf 801722104780570644) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 1135014318951071772) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119165653132) (lf 9150359765465805717532) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972369477) (lf 990866691188293640) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615675) (lf 7969903257133114802212) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 1116999921649516590) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 9297978760649094119464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 990902975072010314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 7748515317645549535288) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 1135020366734786638) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135011022429847708) (lf 1116987273641623596) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 7748299120674179547148) (lf 1876131) (lf 1876131)) (node (lf 3293515) (lf 118761215164496) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074183301) (lf 79169333919760) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 963849490866274320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858267791) (lf 1080977167783460942) (lf 114912858267791) (lf 114912858267791)) (node (lf 942131) (lf 8117459186528457113620) (lf 942131) (lf 942131))) (node (node (lf 1171471) (lf 1008898686447255592) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 8855364982673246896156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6241820693) (lf 909808494965243924) (lf 6241820693) (lf 6241820693)) (node (lf 139105067049149) (lf 103365233573926) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159251) (lf 123158389325876) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 1116985074618368040) (lf 66524279119913) (lf 66524279119913)) (node (lf 12839492374438441861204) (lf 14764728412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3490079) (lf 7748515319844572790844) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 927837185984856110) (lf 1630403) (lf 1630403)) (node (lf 827461) (lf 7674611223571009454092) (lf 827461) (lf 827461)) (lf 3359067))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 1080943082922999824) (lf 129204361715851) (lf 129204361715851)) (node (lf 7584096337) (lf 1008926169741606996) (lf 7584096337) (lf 7584096337)) (node (lf 8120868917) (lf 91270471270436) (lf 8120868917) (lf 8120868917))) (node (node (lf 1140957193) (lf 878304193461829676) (lf 1140957193) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 6862963506918730334248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 14966636582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105567) (lf 8117504234619358806058) (lf 2105567) (lf 2105567))) (node (node (lf 118757323341960) (lf 981884785264377910) (lf 118757323341960) (lf 118757323341960)) (node (lf 94905178124558541550665754) (lf 7895990184446622285868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 6789140484234552836104) (lf 778327) (lf 778327)) (node (lf 3326251) (lf 7969885260326791331908) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 8855446057362144362542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 108861046964236) (lf 7315742763) (lf 7315742763)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 7895963147455695224848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328519691862294538) (lf 119852807913524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 90169885884436) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 107212853379100) (lf 11476885643) (lf 11476885643)) (node (lf 7315365933) (lf 8043537106642709839900) (lf 7315365933) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 8855446081551400173658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 101166076067876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 12013707411) (lf 12013707411)) (node (lf 3825639461) (lf 927833887449972776) (lf 3825639461) (lf 3825639461)) (node (lf 51133398278219) (lf 990899676335603775) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018081) (lf 8117459203021131530290) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 837764094328520748) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564909264) (lf 7969876220142187741192) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227973) (lf 118760544075846) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 117658683621443) (lf 2483134469) (lf 2483134469)) (node (lf 3825541159) (lf 783705503489703952) (lf 3825541159) (lf 3825541159)) (node (lf 114362766885004) (lf 1135039055815114804) (lf 114362766885004) (lf 114362766885004)) (node (lf 1974385) (lf 101165002326036) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 92362466721827) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 738667311078342668) (lf 6241820755) (lf 6241820755)) (node (lf 16980598971) (lf 114360215797796) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645083369476) (lf 100060054863924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 8855274917277769089064) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 990906273405468735) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 7748542339243313807416) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730837) (lf 119857706909780) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248526521) (lf 9150548925446248644652) (lf 17248526521) (lf 17248526521)) (node (lf 1892515) (lf 6789140486433576091660) (lf 1892515) (lf 1892515)) (node (lf 3440975) (lf 8117540285406610391122) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 101166412513416) (lf 1134986279256490000) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297862) (lf 8855401038958056620110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 7969930269934786052116) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 1116985074618007587) (lf 9731956875) (lf 9731956875)) (node (lf 3154452497) (lf 1134992876326518812) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254355) (lf 9932890132) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153060609606779068) (lf 114360350015526) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429905047) (lf 131954482479156) (lf 14429905047) (lf 14429905047)) (node (lf 1515703) (lf 9150548923247225389096) (lf 1515703) (lf 1515703)) (node (lf 15101305051) (lf 1826924) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 7969903270327254335548) (lf 3227941) (lf 3227941))) (node (node (lf 122056126677134) (lf 1008926176385433690) (lf 122056126677134) (lf 122056126677134)) (node (lf 11953940565910645915652) (lf 1080959575597154350) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369535652) (lf 97865930522636) (lf 15369535652) (lf 15369535652)) (lf 3178845))) (node (node (node (lf 9740061023700435124228) (lf 1134996725959720976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 8265105194513416765456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206735) (lf 1080987063388209236) (lf 15101206735) (lf 15101206735)) (node (lf 13724936099872574701620) (lf 7969759141945038684196) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 82209907356971112272592904) (lf 963864889196724268) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 8043555127638289121320) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401685) (lf 14966669354) (lf 5973401685) (lf 5973401685)) (node (lf 2023663) (lf 118758665027626) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 9297942734051098345516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031)) (node (lf 3162419) (lf 8117477227315245695044) (lf 3162419) (lf 3162419))) (node (node (lf 88255274414894044227608610) (lf 6198808649475800924176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5973270597) (lf 9298239972726016966702) (lf 5973270597) (lf 5973270597)) (node (lf 16040943819) (lf 7969939272735994298380) (lf 16040943819) (lf 16040943819)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 9297915697060171284496) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 138546787287092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 6789203541226405904404) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9297915703657241051164) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 9150666047623862812768) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477912) (lf 103365099356196) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 95668451049518) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 1008898681950601256) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357895706) (lf 107759388057668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105569) (lf 115460666966066) (lf 2105569) (lf 2105569))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 927836086876094508) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 114358336749576) (lf 876647) (lf 876647)) (node (lf 3162439) (lf 114362765934666) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 878287698908119056) (lf 4630814725) (lf 4630814725)) (node (lf 2751766537) (lf 7895990169053459496976) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 1116994970223018042) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 103364025614356) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731940485) (lf 819747502097350696) (lf 9731940485) (lf 9731940485)) (node (lf 96218744414351) (lf 981870486713958428) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 909804096918732812) (lf 5704933397) (lf 5704933397)) (node (lf 16846119099) (lf 8117540260117842952228) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 113262784528436) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685277862) (lf 7896134297435675148328) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555816989) (lf 990907373118521426) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 114361557975096) (lf 3293461) (lf 3293461))) (node (node (lf 990895282651873420) (lf 131952334995540) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2097340) (lf 8855446056262632734764) (lf 2097340) (lf 2097340)) (node (lf 1990851) (lf 7674584201973245181964) (lf 1990851) (lf 1990851)) (node (lf 3227987) (lf 14093746258) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208302727) (lf 89619862028304) (lf 11208302727) (lf 11208302727)) (node (lf 32438613270539) (lf 9150422809263519252496) (lf 32438613270539) (lf 32438613270539)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163082014898) (lf 8117513229723985657876) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745222795) (lf 1135014319756378152) (lf 11745222795) (lf 11745222795)) (node (lf 7583670313) (lf 9298140883638609985564) (lf 7583670313) (lf 7583670313)) (node (lf 119311441748167) (lf 909817291058266148) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056887) (lf 11140956198) (lf 1056887) (lf 1056887))) (node (node (lf 12416376969) (lf 136352529055796) (lf 12416376969) (lf 12416376969)) (node (lf 1515689) (lf 8855446054063609479208) (lf 1515689) (lf 1515689)) (node (lf 14832853149) (lf 6051198663690790535176) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 936852083834486844) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1135026963804553306) (lf 1335331) (lf 1335331)) (node (lf 5839118407) (lf 837765193840148526) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 828739304498331660) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 11342520453) (lf 774708756574732316) (lf 11342520453) (lf 11342520453)) (node (lf 3020251149) (lf 8855446040869469945872) (lf 3020251149) (lf 3020251149)) (node (lf 123709085573265) (lf 1135039055815114836) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147479) (lf 6936777502612443775012) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697043081) (lf 1008913530458210348) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376418857106) (lf 9297933724652820332584) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901719) (lf 1004421476508172344) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 7231952437086679138354) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486450858) (lf 94563637559340) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 106390194929471084095537232) (lf 8117315064743311228936) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3506487) (lf 7969939303522319876164) (lf 3506487) (lf 3506487))) (node (node (lf 95119098552453) (lf 702640712344371216) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270537) (lf 1116992771199516724) (lf 5973270537) (lf 5973270537)) (node (lf 15772246187) (lf 120955675049996) (lf 15772246187) (lf 15772246187)) (lf 3342701))))) (node (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 6346436645261274316816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1477229061658427400) (lf 1135009369000722484) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 68727060930605) (lf 6936714443421567451156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 819744752848519196) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 9298275985030361579536) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 9298140915524447191126) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130775) (lf 7969795170742057713700) (lf 16712130775) (lf 16712130775))) (node (node (lf 114358941221000) (lf 1116987276527599660) (lf 114358941221000) (lf 114358941221000)) (node (lf 4094074931) (lf 7895990182247599030312) (lf 4094074931) (lf 4094074931)) (node (lf 12691900407449987498068) (lf 972880879981101116) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8658034785) (lf 7674692309255023198258) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 981886984287633466) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504365) (lf 1116987273641361452) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890961617) (lf 6789203534629336137736) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 120959433146436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 7600833256674315042832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713357) (lf 1008926169741606964) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 7748434233061047418900) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997286160605194) (lf 1116978477548462108) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915460010125) (lf 8043555121041219354652) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089990970752647314) (lf 630578720997998600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754200232120) (lf 107763145932836) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 29139004465171) (lf 1080959579020197934) (lf 29139004465171) (lf 29139004465171)) (node (lf 30239992635415) (lf 8264961092519480180776) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139035) (lf 108858899685446) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 7969840217733447778360) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 1080977171206242382) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 981879282807242796) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 9127690248) (lf 1925349) (lf 1925349)) (node (lf 3162443) (lf 8117513262709334491216) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 837748699420852240) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300615) (lf 963883575726997582) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 8117450179329202356244) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11610988677) (lf 107213658685480) (lf 11610988677) (lf 11610988677)) (node (lf 130853629149350) (lf 819740899725983772) (lf 130853629149350) (lf 130853629149350)) (node (lf 5973385237) (lf 14966423564) (lf 5973385237) (lf 5973385237)) (node (lf 8389500989) (lf 93469628776486) (lf 8389500989) (lf 8389500989))) (node (node (lf 1237127) (lf 117660831105076) (lf 1237127) (lf 1237127)) (node (lf 31339772813353) (lf 981877083783987240) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555767837) (lf 14496292952) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522845) (lf 120958627840056) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 981902379597906006) (lf 188431) (lf 188431)) (node (lf 614467) (lf 9298276000423524368428) (lf 614467) (lf 614467)) (node (lf 893029) (lf 747674511205515276) (lf 893029) (lf 893029)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 981891930814890000) (lf 13355901063) (lf 13355901063)) (node (lf 129204361732267) (lf 9150512881256066826256) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192783) (lf 1008923970718318676) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599317) (lf 9932996628) (lf 8389599317) (lf 8389599317))) (node (node (lf 7600842263877932630150) (lf 819749701120606252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 6420241649148895789096) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 11006631972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 846770195682263082) (lf 2105595) (lf 2105595))) (node (node (lf 14564139157) (lf 927848737836482614) (lf 14564139157) (lf 14564139157)) (node (lf 67623924949035) (lf 9298275998224501112872) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 81372987424776) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 972880880853516348) (lf 3195179) (lf 3195179))) (node (node (lf 1351843) (lf 1135030262339436640) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 1080959575597416494) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108016365720617126) (lf 7748515293456293724172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 30239321546759) (lf 6862945479326081286160) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175328519692063694914) (lf 1117005965339246644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 7748371182666264117268) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 927831143905607708) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 6862945485923151052828) (lf 3020201997) (lf 3020201997)) (node (lf 50033483997203) (lf 9150666042126304673878) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 7231952429390097743908) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 95668450787374) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286629) (lf 9297942731852075089960) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950553) (lf 909834883244310596) (lf 16711950553) (lf 16711950553)) (node (lf 17249050849) (lf 7748515314347014651954) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 8264961094718503436332) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764496) (lf 101164197019656) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 7969939304621831503942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 94568939282476) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 8855211853688846254096) (lf 2751782949) (lf 2751782949)) (node (lf 14832771213) (lf 1117015860944044084) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 6936804515414115024916) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 774711505823563816) (lf 95117487743115) (lf 95117487743115)) (node (lf 103365704237196) (lf 9297933718055750565916) (lf 103365704237196) (lf 103365704237196)) (node (lf 5973385299) (lf 9127583752) (lf 5973385299) (lf 5973385299)) (node (lf 8255332443) (lf 111061680865316) (lf 8255332443) (lf 8255332443))) (node (node (lf 10182836931262867980292) (lf 1135002774548742190) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 837761895305265192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 13556768842) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244301) (lf 7969876246530466807864) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 1135020368882270286) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1135001672419541036) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 81373255860236) (lf 1925351) (lf 1925351)) (node (lf 3342667) (lf 120960238452816) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 107212047810576) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 1008885487811067920) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405666967695) (lf 1135020364117213262) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896947) (lf 108861583835156) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 1008913530189774888) (lf 3154255887) (lf 3154255887)) (node (lf 3154485289) (lf 981870486714220572) (lf 3154485289) (lf 3154485289)) (node (lf 5704818709) (lf 945837291984273428) (lf 5704818709) (lf 5704818709)) (node (lf 141304224522429) (lf 107763280150566) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642899) (lf 131948911951907) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423445291048) (lf 1134999473396285480) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12839366271999406669852) (lf 14967079004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3522847) (lf 107764756545596) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 1117010368419266646) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 95663149187118) (lf 1663171) (lf 1663171)) (node (lf 827429) (lf 765688909715030028) (lf 827429) (lf 827429)) (lf 3391835))) (node (node (node (lf 2751537159) (lf 1080971122617221136) (lf 2751537159) (lf 2751537159)) (node (lf 6862972516324592599178) (lf 1116971880478834704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223377) (lf 1080983764853276756) (lf 6510223377) (lf 6510223377)) (node (lf 8389435445) (lf 6567806592340562624548) (lf 8389435445) (lf 8389435445))) (node (node (lf 44531361882121) (lf 927836092177694764) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 7600833269868454576168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 91266713640998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 114360618450986) (lf 2056439) (lf 2056439))) (node (node (lf 118759605059732) (lf 981891933365026870) (lf 118759605059732) (lf 118759605059732)) (node (lf 94905178124558541550600218) (lf 8264925065921484406828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 7231862342004387381256) (lf 778319) (lf 778319)) (node (lf 3359023) (lf 8117459212916736180292) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 1135039058432458864) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 9150593962542034059310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960523) (lf 891789699281633292) (lf 7449960523) (lf 7449960523)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 8264898028930557345808) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 123151745450036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 91269397528596) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 963859940924637212) (lf 13624369291) (lf 13624369291)) (node (lf 7315234829) (lf 8264898035527627112476) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020455122562727954) (lf 9150593986731289870426) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 828752498637864996) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 14161191059) (lf 14161191059)) (node (lf 3825639445) (lf 92364614303784) (lf 3825639445) (lf 3825639445)) (node (lf 67626072694859) (lf 990899676537126980) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105593) (lf 108863597101106) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 113260637093966) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 8264979109117012951084) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 843877) (lf 8117450172732132589576) (lf 843877) (lf 843877)) (node (lf 3260741) (lf 120959567364166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 119857706909763) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 6862972500923845558288) (lf 2751782921) (lf 2751782921)) (node (lf 120960239353996) (lf 1135043453861691444) (lf 120960239353996) (lf 120960239353996)) (node (lf 7584211053) (lf 7674692292762348781588) (lf 7584211053) (lf 7584211053))) (node (node (lf 11610988683) (lf 92369915904040) (lf 11610988683) (lf 11610988683)) (node (lf 3154468903) (lf 9297942725255005323292) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 828739303625916428) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 936838889694953508) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 107214597963828) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 9150422822457658785832) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 13959422032) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 111063023042616) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 119859854393428) (lf 121508719730829) (lf 121508719730829)) (node (lf 1540280) (lf 8265123224305089069100) (lf 1540280) (lf 1540280)) (node (lf 1990891) (lf 6936714439023520940044) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 118761349382226) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 4765048839) (lf 4765048839)) (node (lf 101166412497032) (lf 7896026197850478526480) (lf 101166412497032) (lf 101166412497032)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 8117504222524730900500) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 1116985074618228776) (lf 9731956871) (lf 9731956871)) (node (lf 7583686697) (lf 8855401011470265925660) (lf 7583686697) (lf 7583686697)) (node (lf 65426780905495) (lf 14966489108) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104999932092) (lf 115459861659686) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10134659209) (lf 136347495333923) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 9298122875837170237480) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 5460866824533992112136) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260709) (lf 8117477222917199183932) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 1080983768276009050) (lf 2214830097) (lf 2214830097)) (node (lf 15369543813) (lf 1116988373152989230) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 801717706734059532) (lf 1892455) (lf 1892455)) (lf 3244381))) (node (node (node (lf 9731907719) (lf 1135014318145765392) (lf 9731907719) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 9150548910053085855760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948559) (lf 1117015860944044116) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 93469494558756) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 963877534184423468) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 8264916056523206393896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882133) (lf 93465736896554) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023647) (lf 972870985248866346) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 1135007172595253302) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 819749693805723692) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 738665112927502344) (lf 1827023) (lf 1827023)) (node (lf 3309875) (lf 111063828348996) (lf 3309875) (lf 3309875))) (node (node (lf 88255274378863047984037892) (lf 6346382602065745772560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294601) (lf 9298276001523035996206) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 8117540246923703418892) (lf 16040943787) (lf 16040943787)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 6420241635954756255760) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415749) (lf 1008923970718318644) (lf 14027415749) (lf 14027415749)) (node (lf 7449731119) (lf 6936777493816350752788) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 1008913529384468508) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 6420241642551826022428) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 9298240000213807661152) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477880) (lf 846766897147379748) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161240211) (lf 107214061338670) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 1080956277062271016) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 945864779774967878) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 118759201898546) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569869) (lf 981897979403911246) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 8265069181109560524844) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 7969939270536971042824) (lf 942187) (lf 942187)) (node (lf 3375433) (lf 7969939306820854759498) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 8855220860888101011472) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523139655) (lf 8265105217603160948794) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541456) (lf 846758101054357524) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 95118293082253) (lf 837761900606865448) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 1008892084880834588) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 945832893937762316) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298289549712696230074) (lf 118758262374436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 10939433012) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986675685277846) (lf 8265069178910537269288) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718605909) (lf 14093639762) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326229) (lf 7969939296925250109496) (lf 3326229) (lf 3326229))) (node (node (lf 990895282651824268) (lf 131954482479188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2097336) (lf 9150593961442522431532) (lf 2097336) (lf 2097336)) (node (lf 1990819) (lf 7969732107153134878732) (lf 1990819) (lf 1990819)) (node (lf 3277139) (lf 120960775323736) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 13355786375) (lf 13355786375)) (node (lf 58827831877675) (lf 9297996761853464100880) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 9150593980134220103758) (lf 1712209) (lf 1712209)) (node (lf 8121114677) (lf 115458653700116) (lf 8121114677) (lf 8121114677))) (node (node (lf 13892706443) (lf 783720904101576748) (lf 13892706443) (lf 13892706443)) (node (lf 7583670289) (lf 8855446047466539712540) (lf 7583670289) (lf 7583670289)) (node (lf 135804250415315) (lf 945846088077295652) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 97867943788586) (lf 1007735) (lf 1007735))) (node (node (lf 14563860617) (lf 138549404860468) (lf 14563860617) (lf 14563860617)) (node (lf 16711622825) (lf 9150593959243499175976) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 6789068426640514777096) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 7969939299124273365052) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 1135026965952036954) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 9150422825756193669166) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 7674692288364302270476) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 11342585993) (lf 878296495806578716) (lf 11342585993) (lf 11342585993)) (node (lf 7315234859) (lf 9150593946049359642640) (lf 7315234859) (lf 7315234859)) (node (lf 16175079633) (lf 1135043453861691476) (lf 16175079633) (lf 16175079633)) (node (lf 8121147447) (lf 7231925407792333471780) (lf 8121147447) (lf 8121147447))) (node (node (lf 79724123619464) (lf 1080958476085461027) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929061901273685835922) (lf 783718697629237288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288981) (lf 990893079467360312) (lf 6510288981) (lf 6510288981)) (node (lf 8658067577) (lf 7674674294856513683506) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644171) (lf 102265520816186) (lf 3959644171) (lf 3959644171)) (node (lf 1126003273486450842) (lf 963864884029063212) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106389051217826615441096736) (lf 91268592222216) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3522871) (lf 8117513256112264724548) (lf 3522871) (lf 3522871))) (node (node (lf 125905692598437) (lf 8043483056850111528976) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352517) (lf 1135007169977434164) (lf 5973352517) (lf 5973352517)) (node (lf 1126030764498567338) (lf 9396125708) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c814502b80be40aa81ec3af2079081e0f382068403079c100420383ce080a22ec57708b909be0f5826e84e707ac139427183d609c2296c5730a5910761e7841c9fbf07b47ef44578aee115a22ac57708a9116e2bb845a89430f44250422983d208a2112c1e9044908ae0f4822a84eb07ac13a42f783da0bda17dc1ed05f512a61e884a889470f44251422383d2088a1f7c3cd07dd13be2ba84ee89db15d427644eb8aea13aa7eec0dd1fb90bfe0f682fe85f307b417c42fd83da0bf213bc1eb04ed0fc61e683f087db0f341f643e9879a0fa21f5c3cd07d5129e1e884a689cf15d427344e98aea13a22c8c5710b2114d62b985348a6315cc298452f8ae614ba299c5730a65163e2b8858e8b1b15c42c645938ae2164a869c3cd21b542ae1ad90d2a14b0f44852509583d642522e0c5c1215541ee0f3907aa01b15d4806503b83da40ea87fc2cf05ba30cc87ed03317ad43ee0828061044d43e62b485810fc220743a183af02f6402c0d180cd013a03fa87bcbd701b20752878c1410292052c8788bfca1eb088c11485df059143ce5eb82d7186543c6611868506611d2e3a581c8a1df06a40ea476390221d8a876c2d517ad42b60a590ad02d91f263f487c88ef720443bd50eb80c20752874d0e10ce5439e3138640a1cb061c0dc50e38446089400585a5040d43863cc8808a1bf1cf440450dd80c2436411342c38df60b0c0ea50db80d217941f850d981c2037401350d7802616ac10250d58b66006c11350d38d1243460a4833ea19f433c721c4af098e130c72150cfa19e12f425c8e44a19f396c2678f7c894b0f442524fff81b23ffa866c17b03413e0626784bd1f01432e0c880d503a94326383856d217e122c3e687cf104a20743ef87c520e2070426c50c78e0e14042a390b1218b0764861c7eb218306843a3c7910e8d42fe0c086b10916146a85ec6b506f916162b4858487b301141ec50bb8aea15c428850b98c4618842e150b782920cea85ac183004d42ce3f1880f9022203a858c56903b2151c2c04da18ba63682857c6e90dde1b42252c65b094902ce0c280b3037142b62ba8fe5214e1a3c27644a582421292855c5b3003608a2854c1cb02d53ae62f680830b4609843f9876d8f1e1db2751c117094d12fe85190a6895712fc25984ab1d4912fe75c84bf1d45429e02e8228a14b15cc2ba84a0a147178c2ef86fa85db079417650a187a2045c252509f8d6a0dfa84ec7110775426e1e884a4a13305241a050978d6a0e0284ac5fd013209d27e9c2931fa5424e163862f0c56170a848cf8507ee3e52847c71d077d42360f38245067e08aa845c7650e59422611b8dc4a10f052c2755085806e41fa841c1cb02d942060f382a7041141fe2e483d48f331f743cc507d839605c283dc5d300a2081a83cc10d00720c7c25e900f2013402409a473d8fba1cf283bc0490401082602482088e7f1e3c39f4da180a208126cbcda10972365a83ac5af0b621afa7f2c5e51fc941ce09681a0a0e314042c0506f8e3a0eea836c7110da941ae38e83bca0d3036408150678756419638883bca0c715a438484730b053fde2e38ff6a0c31d943a8505f8eea1cda82ec3cd0aee15d41f8505b8e3a165282cc08704c11dd640a8774a0af079c0268206a0ab036c0805053824212a2197c3b1065d41461e6806301ca0fc2827c3331fc9413602482048edf20943b7504b8fc2412640e8742a08f052c0b8504581b20412102c1e70409089e0f482269fcb07a47f250438e2e0d5c1df504182fa147222cc57701ca11623f3c7e90fcd40fe0a4835502e140f6358818106d940ee32d812105f540e606c80fea06f02542da85b30b5e09dc81ac18b004d40ce31386448d4f0c6c14d81fa8d471a9c37486a2a0631fdc3aa502f8d661b42816c6c50c1d40ae2d585a507d940a60ef8035053a07ea813c5eb0c1540962f6828b0c151cee363860c8e4b1e5c392873b0261408e1ba81d4a0431e543fbc80b0fed407e0d681d4a03b1c944038674a03703740ea50198d26055419f5015811640523d3c7a7102a1e4a80bc7a7102a1d4280ac0892027055c0ea50118b9a00ec26783d4826f12f40868136a01f173c18f81faa01b1a4c0aa84eaa01707640e485810e9220943ef50098eae1ffc39d5007815240163d388150e59400e23b90018c4a19127ffc6270595184604680ca8b2b15c42ca460d8c221664306464982b20752321c6430dd619227fec5eb0c1d0446089811103a9116631884588db315dc318845c8daf1b5c37386d89ff715dc22c4ff99fce07523cec8150f4d1c86390879c8ecb20543b24ff78d8e183a7fac14b03a91efe39287be9fe7174c7f64ff18e521daa3d6c60f0ecf1e9c40a87f48e531ca43d6475f8ebe205c3b3475d902a1d727f7c3cb07b11da640587689fdb079c1044feb822e04fa7f4c7e50e6b201439a4151829e054c013414d82a205340134fe7828e05140134fe580d208a27f1c39d07793f863c2882510313f7e08a82fa9fbb1bac7edc26505913f66148828f04f6373a7ebcec1052e36fa7e9c29704fa3b9a7e8c63b1e9107de0ef81f685e707a42d882f304553bee7e88fd31df53f461888fd09fab1b9c0c3837e9fa70c0c18a8e7c9df73bec7e8c307063639ea77dce8d06163bea7e7c63b1ed53f363768fcb80c201940ea4fc9848a0aca7e3c047027d) (ReplayFast.packedGroup 6 0x11846075115a1ba160a888c45f20161c6c00481ef206630bc61b87031642445452981db05b62e1c1d38ac30a92444288ac4832015444e23f90eca06740cc23f900aa1db157c2c95033a0161c6400481ef20162c8487e8b87222640cc8768a52a1fb2c8416790fca2270e6c88a80c30fba40cc06a82ad0c4209da805d00b18662c841d382dd170d42fe30b8442a017449c6178ac303b2402c37586fd18662c843888c370a9211b42c191130c0e0b5c5c38bd700de0a8416480d9217d449e38e900aa2270e143f088070d961ab460282dd07362e1a805cb211866402c8895125883214ca891c5cb053a40a4890d0310c1d44360ec910ca23f11b46175113986600240f78b21222630da88ec41908b1446e0b483bea233064c35e8532a22f036c88ac0c30205444e38082e105ba0b5c5298b8717ae036406183a702062b0c22f8481185e15240ec911180de160a887c36f04b20b22884c0d9059143de021820680130024590910921ed4436831910ba096068a884c009220b2c848058c3309064412883c0d902f14416590900b0c8630ca87fc17b034543e68258582a1ef306c52950f38c2e0f742224c1b85b6306a878c4810b25402e16e8c1b87522e1a004c009186e402c61785451835402e0048537164243e42c94ce587ba101a004c009074e2e1c5908ce51fff0b6c5294ce580120efc1aa83a719ca402c03b8b8716423ffc16e82231866120c8344ce5874e2e1c590895d12b206b405c81b7015a3f9c83b8ce5059e43da805cb87164240e46bdc2cf17ad308e02d80808eef05f4355848b0a35002600483be82f3189c16441778c620b22038c58308be05da004cac3186e00242a58c1a80132b0c6118c2f00e239ac0ec8c370e0615a41aa8bfd07622c841c2910514a6002427881690b0240e407f87df17ae036c3c282cf181e2e1c30f839b180a05ec356900b06da0ca43f740099cd60764381835517fa0d145908385001205e40218077040e08042d282a104521ddc834864321e51dde0ec870308be03ec2c182c50fc62f5c3b1820d048505e683d8bfd1642256481c80ff020e2f5c87180cd01b6117c1068c0f0b0635ec6bc861f0fbe0fd43d8844480e32b0c6118c2f186e2c84038817921fe2e1a0bcc1d90e0601bc2c1817788da11846199001181d01c60ec8c370e062c8422f858300de2e1c16d82dd14a6120c619406f8fc241243ef8785070a0e6c602817b0d5a0dbc0d18259013a0ab2004c1d900da08dc037807100121604202858280130ec44ad89570fc61f843bd904921e205b409281a1038605ec0bb817906560cc400486810eee0bba611cc231cd6441452984810b2a05a40834e6b854e41da611c3551642308c87c859502d235d2611cb2100da08dc0398a53090241142ca81050a16036c06b8c23181e0fac11183dd1cd5441659082d505c22f5c8738c32a20712042ca51018f7e1e5a87cc48108fe432287ac1d102e1437636590cb900e1f82864cc33217f0b8452950ad818206ea3b6c5610b251d3e3b6874ea11b1fbc3ef4c29831230a202dc05900b607523a6c0090e9941fe0e487f0a0f3010c10050718e0615242c050598c4e0b1a7ffc2cf05ba0b6c5eb8c331ffe294a3c5c78b0fd54106090865b05f940b60058017027d403e2e386caa017076487c4eb983c63ae2415d08d044d20a62b4900a904f07a487a482583d242b2411c67d219112fe0f484be903b07a486e481b8e0e41c240bc5c7205920562b990ca902315ac85f480b83be41e2402c3c320fd1fa62f990588fbb1c6c32247d18ad641023c8c039201d07ce0ef81f284c3078c1304417878e105a2c1c5690b050cc61d8833084270784109421583c20852209c3c708250cb61d8832c86570ec4195436b875e0daa15dc3b3057507e60ef81f883eb077c0fa41fb83be07ea177c1e505dd0f561e183d4892b0f2424a43e3878a0f8a249c3c9092512661e484988a3315ac28c451d8ad61472221c56f08851d263c887488f171e443c5477f8f221dfa0e4c7e903911d163f487448f731fa43dc47a58fd21f423c7c7e90f491d6e3c7875a8e671e3c399472b8f1e1caa004c7dd00111f6e3ee87da8e631f743984803900a200a3dbc8050f6d1e8e40287a28f8f20443e347a190221e82403c81d10351f3e40e87ce8f0f20743c347ef904a1fba393c8250e4d1f3641287cc8f8720943e147b1904a1ec23c2c8250f091de641287788fff1ffc40347d98ffe1f623e5c7ff0f951e363ff878c8f071ffc3c147d790161f5a3d4c80b0f511dce40587728e5f202c3974771902e1dc23f6c8150fd91c7e40a871e8f7720543dd46e590561b923f9c8270dc91fc641486e48fdf208c37245a38fde168a3f6c7ed0b451d3e3f985a28e9b1fc42d141c98e9a07223a4c74f03911c9e3a481c880131c9c00447238e46002238fc71f00111d0e0ec85690b061f8440e874302f6068435687df104a1e14186836ca1b71074223843a8d4f077c2e386a686d30ebc1b4436d875e0db21b7c3af06dd146e2b5851a89b315b426c44db8ada136a222c56f088910461e38410882b0f1c20a440f878e103a24bc3c9092d16062b485808afb15a42be457f8ad215fa1ecc3cb07b1429e0f490a6a10f15d48434ea387a23a8a827c5e5209d08260f38208a0ef079c83b506383b6418a829c65b20a540461e19010a053)) (q (ReplayFast.packedGroup 6 0x45417b4c39819230f461c82e922de14dc29d81bd031231c28b7cf6920c615743ef8c710f0a40f28b6c15509d9457e00483b7074e457c3b4516b829613b28b4c2e105be2bea8b3c56d075e1a14174832f0eff1dfc37251158e0644528b2d0d9059545861e883cf0a5d457607282caa2b70b645b9500385b62f0a453c685065d1ed622c909502ed05fe004916302fe1ed44534ac98832400a3dac0091592423c00482e10ce20d745a647818f021ed2892c1430d0a41fa88fc18d03a9437638e8592a0071b9c37585331b9b07347fd4c438d5a1aac6214ae386a60efc10bc6e90dd6085a565cdcd03452b263388c76940705ec35690030345229e00487698ce231ea0bfc17f0ed22b8c50188a721960b7c55647698012458c0bf876905be2b2416c915b16e52b2686582df14bb457400447698a9207640bf800908de450c3f0904922c11d0e02380ca8c0315243a1417f80121da45718a03159618040bf48a785b22ad20bfc47302fd1da638180090a921da45418a5d08da1d0a3b4c5490e0600243b48c4508de1d0a452c3af0f0a1c9c1b6814105ce0cfa3b4c5490e06002423987430ce230f2370c17d0a3518062a28ad28b470734299417f8d5a0ebc1708a9b03b60b7c16c88a7114a1c0c2b485830dc243743ef87ef0c0a18043c2866302fe0d4c56482e90d060dac2d18769223e0db20bfc677156a229c45283bf224a1bac1b6836b042e05fc1308ac90ed21a0c2d151638ce229ba8b0d1611786028c0d2812d18f545861cd83b7227a2fcc16a835d16c5457e16f915d8ce22eb28adc2d905c20e6c1db913d06ba2c32370c6e10c6e437210bc217059607441a051598e7a1daa8abc5e500d20fba892c2e705d22b2410b833ca23f05fc13050cb873644f20bbc0e502ed2b0e399879a848718c424340099586090c004906b223d30ce0609054985f010402d802697af432c2c04b87839a0412590c5fd1ff5294e35991248487294c121800922920edc1de8c2f18661bac5c382dd05a62c845eb80d922ae41128a2c14902dd42d606a8102986f0804101800d0b4e09ca617ca530186294c1218107001241a48a48bd718660b5c03f8b2098531f3c3f04ac380124524619495d8c4a1f724acc07b004e060c09d81b88487294c2418a530902090a1b7c17b06dd1d8e0c18185004d090e6178c3314a600244ae89590486076456180c1076e0ef41ae86eb16420b5c16e8bd7170e036481c82c902c601ec03b8265216a06e2121cc3314a6451456180c1185e1c2400483b720ce0ef461b86eb1852160c3f1876304862e1c16e82d316422f5c06c903922af092416542438486294a8a2ca53185e00248328c3722861f8c8a28b870ec6090a8a2c009076e0b748a2436f871e0dba121c0c300120ef437583b7068a0acc0f7835d16420b5c5eb80d920720b2c036820b0485455603b8026a2a70ce417d5097830e425a8a8c60f229f1ccc3fe514d8d161bea8a5c61f0885195632a86faa2931c6c1de5147809a3fb28a2c35d1641450686d84389853002429b853b185206f289cc7a1080d43260eb91430c3b0e3c30e4a53a272294c8a090c8a28715243818582a2832c8416a8bd7227f1c6c87350c9a2724324590513d877a098c37386eb07020734888513b82f60dbe356836ea2730024895c35d076d3fd62ba8ff48edb1c643b6510f8f461f92037c13d0276009a004c06f180a00223c0c7c709b5071606681c5221d01be619912b00de0e9c5c3800901820b4c3c0512b9866294c03783a7225544de86c82c8a1bb1c2486e9062a26b1c3c2af90f0a267120c321406f801201bc8055131858a0b2c315827480df1c44037512b85be2e1a889c75b0f353cae0e8816a981f1c34889495b81a61112037cc37158600248958c2f00de2e1c4ad8c33180b1c6c8054bfd8d7a14d24adc46d070a1524303870303b2160c3f087e5100e200c36586e10c79255e375900a80e302ec057802680df01bc5618c37225630bc61982790a921c0c0ec838512b6255c38d839b180a01c430ec6ad02f60ebc2a4870303b215a43ef87e10f0a4124403836f06da06840d186cb201e020c2f6864d0216182c3fa87650eea1fb413082ed0d0618743f7406f958630dc895806f185d1e065eb80d9065301fc07f406f84f200241cd8c05065201bc52980c300fe041a037c2790736301419486ad02f60ebc2a4870303b215a4004822d070a256c4ab847320c61f7c3f0806f0f0a412440381fd03fe0dbc1b681a10d96403c2f6864d021644c41ae87810f2640441a88fef1e550ca6356817b075e152438181d90ad200241c2845f0b061f7c3f087852092201c1b7836d0342068c365900f010617b4173864d0066042c6078a5306ba03ac31b87270fde05041948677067e2ff2898c7750fda0bb434186150fdd303e4ad895701d211e40528c0f0e5a185c3ba87ed0fde44be34182eca25b11fc321512b801244a638e900a8d73003c17d42f58d72062c17a8382a223098c16451058f9a1d0287ec3d92067107421a500b86ba0efa801c6cb1b9b1d1c4104c1b853a3732004c0091642306c8828a529fff09dc1564d7b83a205b2004d11100122c841d38b871ffe2c840608b8720d235ea004d003206630bc61b8703158607642a485832222402c38d800903de01bc87e8b86a24f01741135003a0161c6c8198c2f2006) (ReplayFast.packedGroup 6 0x4340928a5b0e4a346c25e81310e721f5c212809d0df21bb40e785771a9e06ec3628553083e34e431f8acc8e4b00cc08683c909761c948424a5b8336296c6a74a6194c2352252dc4250842346c69c8a5b16630fcc6924b07802a032a56bd23d1a812a4e2ba857708060fac02f8cb094ef203c34d4a6189a6349452dc5750ae615dc1f483eb0b5e005420e4a57807a4842526c5750aee352426983e91a49285609a90df0ce9159e2b386ed077d159e50a8566947b120c3234a158df21bb432045678ae215d450a8567191231542b8857519121bb41b083bd073646846108c8f070a0ea46208ad70e0e18046484567994a1bb4583835d077a0e6c8d08385075228f41708ca5160e0d7437683bd073646841c283a9147a0b5c1b083550e12074c2b885750ae6159c06180ff02d2352464985651a9d28f638485750aee2cf458c8b3115262d5c23386008acf1be40e985750ace15cc2bb8a61149a29cc51e8a5714ee185c16591110cfe082c52d91c10d621dfa5b6c0c306512c1e2bb85710aea314c30b857319021bb42b3835506c20ef41cd8c1f1876322c1c28c3f0cfe1c143c3c6b10f0e30e250ac5710aea28545d88c8905ba0d745a84a158aea15cc50a8bb31906315469c8b07085e353c29c8c68960f331c14b8d54942b11b42ba923f0df2074c2bb8d3916da0b74169835d06c228545aa8b070596434c2828d251a9205a465880ff07ee10b468d4b6d8e120d1437c81d30aea0d741aa836115e62e345da82d70cfe14145b6869b0596204c406820b0fce1de419881c10b0948fe17082df06ba2bca62ac46d0aea15dc2308c54a47b15d42b98117094548ee1e89052a4730c7c0fc4ad580be0faa567cad50a762b3a1c0c6bd03260e0291bc5eb242b172490a476d88fe1db291ad06b152d48ce1b083bea46307a40f3824e8d4b1c4c352505f82161934186813520be0bba878c71521e148be1b28274a45b0a743c851ef810a17ac8f7522b8dea18fa914c2d503ed07ee18d829903f5489e359852ca44b16c4114522384e616bc1135221810a029290fc16103a948760c48534a30702142f584128f5b0ccc114477386660bea3b0c29d10150bb6349918285cb02142f587ad0825097e10982e50ee61d8212ec03d0ba20f52108c5cf0c9a07e417687750ea1083e12f825d03c2083c108874c8ca3043c3288496a41348240fd521b861a48662e6803b24321e6c1ea52198216478e39f81349013478c4045213a4261fec30752178eba084a90ac3d52042182a909c7992021484690481f6a41f007417b520d80aa01d2905c4bb07a948268f18758a40f0a740fb52058bda205a901d0310c15480611e81f6a1c707a487151ff8d8a3ff28fec08d04ed47ee04180a4a3f317f404c8276a3ef17cc20951f5848a415a8f9c7c909b547c62f28069045547be3a887590eaa1e7439887f708260294235860aa3db02148f051eb89ba47a602f83eea3cf021c2f98414a3cb021405451e38f320f528f0c7590e6202a28efc1210cb60bfa8eec72f0149476e02885d31fdd476604180a8a3af03b4052472f8e5e1d528eac08d04dd402601c9008a3a7137485051d189fa19440878494a01340240fc467383f619cc8e7c7ff0ead47360278feea397193433951c989fe2c5a8e3c05d044511ee23d91b4a38b0ebc35687eea227444c0fb449f8b620fb424f51c383d607a4163449f893e13ba32cc7130c81195632c8654a38319fc1748349065946fe35686ca9c6338c418f8e909fb7009c86c8fdaa37b00e40f951bb83ae068a8dcc14b0b221ba427651b7890a46d638c8594a297034c8a551b3829605b28d8c6e9235f1bd4320444383b603442218584a35b064c35e85308d431c5435051ab81aa035c01351a98e2a16420c1c1850306455603d9154a1db1c3c87651a782f61ab41b651a58abe1c3c1d186d4a3471c0c29d8582a3430e9c1de519f83b611bc2c2519586be46528cec2cb22621bac7f1513b872a096c89d519b8a92068a8ccc48120891e1e3c387f2a32f15245a751958e2e0efa501c38f1405464e6c7823d1d291b8e3f187e5101e200c34d86e30c79464608d8026a31f150c2a08c7898c711b46314acd88da1184566518d83b205f429e910ba21616028c5c2970522370274bc297052236d26eecddd051e3a5a8c4cec5051e37fa8c3c6991e91461614a828d1d892a9e29d8549154d324e28284f9190a14ec6494fd79fae0a441478dfaa307055427751818d56445208dc11f023607528bfca9715520b7456f5153830e0752179c2f322a52c861398629164145f62318c5e98c71184631517b8c62039422d48a78286229a84bc3a5212d299e5338a7f08ca317a533c46f08c2299a8bcc5630da9427e0c3909ea2ef05f42a09072a2eb41dc101820120f6169c0069173883a10e28b8c1430d0a07243be832ea2df038411082caa2cf00fc0655003a006063417b515d8c6245728b1c2c503a20d0a801d03b20060be28afc5fb04e91da635586ca82ff1da40bf50038cb214c2221c4430f6f1edc3f2468d86761a3417e476980121da48b14c3985d240f23b4c0090ed20e741db835d200645a48658c38a0072d8c16d82d51786432c5f94c398ce20b645f44769a2be0d743b4906b074e45a461c4c718286459a61cd00316c51da68af835d06aa00243b49169074e19c461c8c76987b))) (q (q (ReplayFast.packedGroup 6 0x1eb400b82fe9fb7470c7ed51718ada45c275cc28b1d71331e29c8cc6a41700ec9054211861608428c0c53b2301110e234844285e701941795189a31646228cdc1d92335208e27d88228c030e2c30050b3a4964922830d0b320c1073e08e81ce9aab07646aa4d258ba2349266bc53d19ad481e01a9206a45b077c9165255806e0f52929c5c91ff9463e29e918ea1e7118c87947778a821dda40dc5691035490e1459242a3731c6c1df4c3388f230ca8d3c50b237146961c791a6a2871ad48d2508583b2450a529c55b14a50f0e1e190848fd3078c3f4479183be1e426a0c4751a8149460f481eb249f3bbc15b8ed4a49b0734081524b85aa0b444575249907e0b3c42152478ba64202922c5d1099634928c9d193047635d2921c0830bda0982920c04d247b06d409f5229822204fa8b6c69322d90cbe33f832ea423023404482c8a413160c3db8444a40b3e847df85151f6d478e0c4853098bb1bd4378865d217129f603383ea94cb072c0dd449f802e053c24f4a6394ca298c232847118b9298e5328a6308c629f22fac5f508392996237846d08c229928e7c5dd07d9472637a857502a613b48d1c06303a9447e1209192a22313242678e64a14b42948308d98a14b42cc8528f7aa167100485950df863e0c2c71250d386160c7c71150bb86160c7c71550b387ee3e32852c3fb1ee141866ce83f31b3541761fb8ed0a0a7472458e5007a1463f2c11441cf839e195417e45778aee036c0ea4d558a7a16023dec7d70f79353e1d490649a9318a42e14d418aaa2b2656485929a7303442358617088934c638e85908def460c2f5843d0dee182a692c03d2411346e04682749a171bac37886d099f320548aa85738ae6447a67ac717246533b623c911699d33f9c0b54cd782fa3292663c4f3102230a42bf4cb183b611a48d14ca583b2068a64dc35502dd324e59d8b4908ce2d2a567cacf15a13246383918c991f091c0404c6f83be1e4483087e898d316a41034c55822a04fa626c1b30e8531065ae8461168130fe00b82fa9877091483d4b3da39e07e2598c249214d2b96046827295af06cc7e34acd86660be2561c2fb07051c963928ae4952719b463e47a9845a41ea392cc9b0a7a327a391c1970d82159237bc635090d194628a86508de7045417e463f813a10e22ebc24b21ed154e0218fec89230a2c8ec8ac31009074e39187a923050406859869a81df03bc6988d550bd6040468d81d31a9e12446a085150966154c3258497000e000c20a85678f4e20122a9c5eb0f7a1efc3d48797082a0004402449183a6353c6aa81011a3615d42b983d120a633e491e8cd70076132c08588050f361cfc186813483a7040468d86f90dda15d42b981d31a7218fc2a98b3d0de612446a084a3214a005c2d8905d166112466aa81011a36159c24886f71962175c3c9880500762a4c66b81651a91175e6aa81011a3617240778d310bd60f1c2ba85770f3a104c21f8d2521a6017c676905d03c2175c3f646f78202100468d46f38aa603bc69885710aee10345668c4a8aa7040468d84cf19ae48f46a084ad0aa635220e9cd5501de34c40808d1b0bd6159c2b88573085e331c042803703a615940cb86f3099e335c91e81b51a82342c245829f200e1052379c5710ae6074c2b281970202346c2178cc7006e03bc69880851aaa15d4402879b0e7e1ccc054829f1a1606d466b87250262350408484a283a7040468d842f198e00dc0778d311aaa17242f586c103a620143ca87f7052e183a0e9c4cf09722b5c66b41018de610c421586f90dda18fc69c8c3b1a82159c37b848b01de34c40e985710aee30fc6258c75087e11ac692810114d530fe37c86ed0c7e34e461d8d410ace1bdc24580ef1a62074c61f843f08ce11a46928a6d02032e340804c3f8aee2b362368c4c8def1bcc61d8d410dda1bdc61f84bd095e335c5668d48987f10ac59ec5770ae631242b88c6d0df21bb469c863f16791bce61d8d411aaa03bc69886f30dda15cc6a786d1096a14543628c72987715d42b984a3214a003c610c5a91fdd2e362ba857715a92a4e54983f51a492cf62338c6e959b059c34f90ba94c3043418b8134949b0a2c90244a98b6e12a2077c5750ae603bc6a08577149a107400e84a294b7478c3cd4a4d81de35042db90a481df15cc2bb80ef198e023c6aa8429084e10746a78d1b0b4e17242598a4d19ae043401d83d50f361cfc0988135033a342c840831f19d129362b385770ae603bc6638423084e023c20e85af149a346c69c855382ca100465840ef94b633d40e7809d1aaa0a2c5308d4f159a03bc0de83a70d8a12d45d740ef8aa6335c077804d0dda15cc2bb813f003a10742d3900b040d2b3653086f30dda1b42530c55319ae355452d8cf5051617b41e48a61036a2b3436085c7084a183c68d87fb09721e648424acd8ae215cc2b24a619aaa342c5308a5b19ea0a2c04185ed0ae215cc2b28425032e346c01b80a90e661ff47fb4a618de61bb436940ef81de33a240bc7330ffa205a077c0351aaa0a742e58a5b19ea020c2f680ef0e5a1ccc39887650ffa1d64130860b05ae07da52dc5730aee1ce604c85fd083903be01a855319ae355414e91fb0e72346c52d8cb101de107c69c4a5b8ace05945304739879212e404185ed006a0a742e590850f261e6c3b2875b245209822a9cd550066) (ReplayFast.packedGroup 6 0x90e5d082430d3a478c95080fd23114a8612191e30d3a2e84504863102d24af2504d2a105be0b4c16e8a08a57b121c698842b0ba9478e2d392490486478c92c85a50c66036c081803f0b561be437a8169257a057403b85770116109c01384570236421c1f752bd84861a742ea51e3a492090c34e8d6f1742169c950863123c6298c925c16920b5478e94492bd204602341ce9166a0473adc14b8dbc8d3b092c83c43298ab61b42121c2430d3a2e8481185a70b4a478c31980db1ae22b94194502384861a745d085a72046492c53b5023a046090c34e8ba1249240e482285a5257e1d7c2168ce4a047090c34e8ba10b4e29dc925924917421a74121928114ee03e437c92bf20454a7e0348226866b019419a524b95ca35c2811d29d243d090e9248ba10d3a255c94f9023048634c492592c08487408c94f92c104864a82960d05b254218c45318eb4a4974a842d292bf08561d7c6724e759d8209fc73a5023a582094481182510b4e16941a98d71249608aa960d29f25424afc94e8ec504fe1be40b081d5058239da94fd29f0b4e169437c92c106a6094481186330456113c762800b002a01948c592a503a94b0e73c827d1b854b0616e82df0b4e3b1413f8607231639dc50e839f1a354afe92b8d70a57b3adc94482971a3636f2949c0dd252535a613f8d68a53f255c94f52bb852e09fc6d8529f9ade4a843188eb514c64a7c5368a5121da19c4542529f85b611945a052899d6e09fc73951e384a2408e15f8d719d8a09fc73b4a938cd22a4a34ecd7124922e84811929f251216a434e86eb23c6402c95d529d839a4a7416252bba5720b6c5288a830cd22a1295ccb1f256f2d8c3348b64a56b064c0c483ac8d3b0d7c34e863125434a8450c82cf147d4a8616882db16154a26375905b20164a22946ca5105a22f52945c06709ca0fba944c5d30b4a080400590a50a160fba91fc37305f9408e6b88ba10dd6402c91f475f8ebe408c828523f8ba616941009077001629dc9448a19059e48fc51f528985a20b6c585923f8c62121c1f690a4a0a318c437c83f120a2005491f5175a2ea39626b8d2491742255c6b8525d85d20cba8f1c6f10dd64a223afc6310ebd408e31886f909ca473c00a80e1204546b68888e48a2eb18ec7334d7185ba0b4c16f8201001641dc2e985a90b4a1bc43758a771412282c31883ed214a121c34e8a1b0cd24a2450e469d890e080400786f10dd61bd434e85090b0e426c8ba8d0b235a478c1d64ba1a4fe1bac8058ba0976731c45d94ba19ae24924946928b15f21bc437c86eb17420d545c884bf24b239b41068b70a4b3036492c92a097430d845e18af9145e0b545b88631174205740b48ebf0dea119427e8eb517664974276528b9ae24a3492486eb20164ad49408a77251635d295acaf9256a28ba583c00b160d4ad60398d74a56710b42ea52b186063a0a957c66905c935c66b8927ea55b0c3473452ab95e20b8451452a5835a032a750cea105ae0b8450f52a395d20b5c5b452618aaa129a91fc067204744c481182c48ebf473c1f4801501c2472489883750589084e3af82129ae30d749468d6f2492169c2d286f51ae2497491f80fb24b24984950c6f924d605740ea80952541496637886f90dd64962950d2a524d548fe67a815d02d245a475f84ed09fa48fc5154d71a51a35bc9248d751ae229dc945d28b085a3a9a19ac33504514a2e07c85a70b4a1be41fb84031d563afc22592a707d218cc93584e52046346a6b8cec51aea169467a835522d235c431882251cda08dc750ca0705b22b9a6b8cd751ade16949508d711d4e10ac2168ec31a164a2c33686c5175d35c61fb84031d564a8c75f4d6f9d8a18ec75a4ce599ca3a846b783f51ae13a861fe84031d414aa60b4815d09d94a9e225806907d94a961ba9130a547142c1f452a194c6121c75a4d738a1645aa672cd731d4a0fdc75447c387ba339426d87c30f3d443e8878584a53f1204940c5a70b4a4a0231ec7050c794a761ba809522614a461ba8274a51b1bac94683bf170a4a44943d28717854a462d4835f06ae496c10090770016003c0218a7725214a3637583bf24920d74946529b9cc60c3478f529983b20402949c08d05894a362d4925b040241dc005800f00864a2c9498a7725320d5494652999ace19a418688011b164a5e1cf82fca52b19b45145293a51616a453b916906ae4a4617d928d1b160c346b35169a2d228c2946c5a90b4a08a417d928d01da281c947c2371c2e0c34764528d9b5e0c346ea528b95d20b5c1708b6920722882944c55f0da14a1e3368baa94ef29dc942c1d101fd4a0e06d8632a503411431980db020949fe37583bea4fb161c243508d8d62423293dcb6905b228820bfc17f178d49e65be8baf0cd22eb293bc01d019549d606d80fe820314140808584a4e71cc4910527185c227da53bc5a70b4a499c07f857701b218ca055c67f0d35029e3f1867f14ed00060558001014d49be2348ba0a4db10047ad480195fa0b84519463d8cfe18f434d880f100149ae06c82c490071f94401863ca4d319c43368bc6a4cf073407f526580be0fb2177c64d02160bba931c631239d498623c8632a4bf112c8e7525d889640aa92bc5a70b4a495a92dc04d040130fe1998c3f0f5949661aa84bea4af0afc113924b802a09ca924c6eb07790bfe2d485a50666)) (q (ReplayFast.packedGroup 6 0x2dca4fbc9f705aa2a7a973ca3305aa2dd2972c14309b14a4e9499130a5c74b8c9664da9861636a23c3c3b10f0d43168628582a5bf11cc96f52e385c22882970c2d305be28d296fc467144d4b168b482dd25894b765b182cf17e54b568258580a1bf1c1c5b150d3a5aa434a741d0df1c1a0c3474152a3a5460b741698afea5b7412c65252d996c60b6c541475fa4c61d7a968d2d125994b5e02f8456a5ab0c3418f8e88978319a45e052d385a60b7c520529587e63a9a401c46d10054a1e6ba830b1b151e063c08444a507002c1f650ff83b20e3487f52818a6614b40c6909aa4b33ad411e8d9ca4af1c242c2523f8e1215f2869d0bb1c29382e8698e0aa42f3ba413d8ea6838f071c2225091a122368a906d29d03a9200e2828802a2ff02f40a650f986f60752401c7091006161280fc11d03a9405e927863b1dba0adc77c417f8b5a05fa7fcc15506813fa62368a2c9bdf0fdc6f74ee18802369a6ebd2170ea135f6076920c82ff255c0bf4c0d8df21bac005801500c20194065901f07792eee528846518192ece6d38f8907ee3e6253bcfe901e9090e1fe8f8c82ff05fc1218a7686631de41984a77a50611e453b86eb077a0efc2d385a524b218ca565ce6306123c7a553c11d247d1dc624081028e5f119c57b42e3806a0b8c8fd42ff83060752171c72f03ed090e0bf824305c609ec14882fe8ed31bac1de80ad035a1dc217fc5a705fe2b9477c42ff81b202f405886eb077a16ac37c82ff1ff10d5e0be8acb0ed10bfe92b8ef885c705fc12181ef0b4e1694171835705fe18ca1abc6eb08fa164c21885d485ff12045db928085c705fc12182e3047a08bc17f8357154e169c2d2863301b61bac1de83ab15562e1437c80bd08f22eac9149281025a449c70b4aa781b21bac1de83ab077e1be405e8bab245249646be435785fe090c17186eb02fe2ef41de823b178a1c0c5d98aa7075a169c2d286330dd60efc2d580b108f24a040ae8356954f0bfc5de817f04860b8c11d8bc50e062ecc555823d045e2edc5534bb38dd60ef42d585a70b4a184c7f180ad017206b45cc8b850ee21ab43198577029a05445d98b9085ff1bac0bf83bd17760eac17182d70b4e169437c80bd05fe18cc54f92a316d6036c23c812d245245d217fcbbb0dd605fc05e80b1077a0e7c1d583bf04860b8c11e86f901b244c491482ff24b235f45be8dc79bae359a6bed281085a10bc6d28d990996359a5ddc5a5048605fc17182d7045e169c5dd863316de11e4940912708da3b525ddc24302fe0b8c06086eb077a0e1411e822f013a1bc46be8bb72502117c2178423154e371c5e08bbb0e12076429e90f919ad2ede37583bd24b20efa553c6eb077a0eb43789281085e108c5538dc7176e150c6d24dc7a56a14ca6bec24302fe0b8c06086eb077a0eb41df823d045e45fc5579259154f1bac1df85a50de24a0421784231b8e4a542998aa71af9371e0c98aa71b491dc637583bf01b24a548ce4753a02e1052171c6eb077e05fc1718af70ea644d457e475395d20d843348afa85c705fc04e824301822a2437583bd070a0764171839f15da05ec1b08afb0ea6329482487e110362bc23a9c54715e10b8e04e8a890dd60ef41c28af901d216ac2d385c50b4a0eb457e82e30c66036c23c80b1017a04147f383578aee062c8aa42e383b20ad431882e315de1dc42338753034a00e40fb417f84860d5c0bf822f1dc20a447ec828f24ae371a770cee102fe4b4467a9286a59f19fc0804ee182fe0b8416e8a2119ea3b826ebc3091b151dfe3bf91c098e305ec400c12d218d05fe37583bf24924b34400817f15f120061488fd9051e4b3c1b8830b1bad05fe0bf8ea124924b341c286f10dd6281c0eb835515d64b4c400839f0da22bb429b817b18e206843a090490f0a1f8461c906315ea155c57b52d399ea2bec33492cc82ff49241ce92cd259e2be4924839d259a4b3c1d58385100233d4334817ea59f16a42d382911fb20a3c13a801d06160bf46eb52cda59a2c7a1abc6eb06ae0efa938c31f24e10d5e1ab8242a52b1bc437c86eb0dea0cd4161435786ae4a5496881f106c24a1a94ac35705ba0b8451083611dc34a548b44e2d85d23b821abcb71249214242d38357163e38b457c45098df206cc967435796e21be41ab8509259f1d0c0ac80dd01160752284d2cd2492169c2848e2d852209ec70dc31f1c360c2c68d83711c5914261aa8b7124920d848b48631259e4b342d485090cd22002638c12d15e1142637886eb073e1b4417c842f21bd06962a49085209606921abd2cd2492169c1ce81b31a360d5c148827b063e386a1abd24903660e741d592cd16e218c4967880115da1c0435683570cd245a21abcaed068a16a4375861306ae0be457590df18e22bcc243850923c54b465c282db14a14b3e503846b15dd4b3657482df141549c62678d249d433a8416e92709d4327d416f8a8896e328247508af9145e0b545b846018e061802965c3ed01c20b12931d29f00d2498a964c2351cd93fe694e8ff8a58f2fcc1688a82a58b286c16f8b628487090c93f52c394322844960c467142d3f467e88f3ca57f019411452bd9b1e08dc76552bba5764b0a941c5a70b4a41a494181029c030c347004e0b9c160c3474052a597ea0b4454252a181164a928f1c487085e1642121c95704852e8668d839d0c21) (ReplayFast.packedGroup 6 0x4b9e8e784ee91ef0f441e682ed11ed4aae0e88104a54707440815245873e2e22514ca2916d547ce0a58510a3830ba43f187df0ef61e148e082b706d1431e86391f3226a1bac80580a70dd64912863c6eb20161bac8639067014e49161df836125dd431e375900b0dd60ef405383bf06c24c741cf83852556491497392fb254604b498790c705ae05ec576531da0164bbe95592ef0cd24a8a98dc17b071241ca98ac47902054bf697e931517114c660f481ed06794c0e2fb8ae4a5f72a2416b8a9ea5df2bf416b8b748eef15b43bb86ab25db1f3c3f952e795ee4b8e16b8b6ea59f0d4c1df52ab96e60b5c57d5289a0920682922cb6b05ae2bc28f9c635014e1bac8e4d00b16e135263168d48a3271204082516988ca1e0288fc21900d5054e27584e702a60fb2861c3d1079a139a053c957014d2f8e48389090b8523f647d88fd0b852ed647888f30b852ec62aa852c90271ac40c0851a814f204c5f180a696572cac27e84f517592cae5d285031769029e409817f0dd60efc10183550c5e0ef43af8cf50dea029c77b90c322d62cac5d884f909fa2efa5d8cbb109fe2e92861c35502d2059c0b08511208a40e46ba8d6709de10b481d842f1b32362c6d2830924893bde574876995e219b457d40a7902605fc37583bf04060d541a2862f077a1d7c67a806d208a40e422f8769085a3bdc57b8af115f62a242a380a69def08f451cceab07ee3a9a409ccf50c4e28e44094e2d9c2e08bc70a4dc988ca03443c04be397c6120482d4be38dd60efc0b4919897b72cac5e4c23d1d7d2cce0f581e924d52cae37886f90dd6368c25f8b279d7e08bc76c4a39941a28e4581c66d170928e6506866d25c528368b48bc293ef447c8c94813a5562eaa3bcd26507d20fb48d98017239206ac09f43279dee4a22138c34b0155096e0a490d102d60454920417f82fe189c2d485a70dd6301467a83bf077a0d544fb8779073e09c417c825b141a204c19382cf181e2fba506ca0d059e303c5e94a0d980a303c58e481384b61bac3bc817f0c4e27dc40982cf0c4e303c3368be490270efc2d48355077a0e7c17c85a704e230144098a0d1472303c5994a0d86aa30146078b26902730146078b0884b705fc31389f719ea301412d8bda864f00245868b2b14722cda12dc5690dd60ef43bc839f20ce27dc1c283bf06aa05fc60286250c261c1c40983b3059e283458a8b11151a2c4c06981d902f6096c28284610b0a1f7c3b787850e4e0aec1938368941b05fc60286eb077e0d544fb8779077a0e7c31385a704e216a417c881325f60b3c1688a0d141e28e612d82e91c5a0a4414b8e6f20ee3722409c7070dd61de483383bf06aa0d140bf86250c4e28e45e68bc910262ac251cc9f702fe189c31286eb077e0d141aa877920ce2c0c16d91330dd60ef43bc839f02fe189c83383850c4a28e44fc8a3702f6430c51d4b038e0e30145818b011516204e33f81d908c204023bcc9f702fe189c6028cf50ef2002440982cf17a32d9c3388b4c90274c0c5fb47798ef227dc37583bf06aa0d140bf8c050c4a189c5f182cf23e64bbc5e68bc917b22f4c33f86ff236e13c428580ab10262f428f9c17f0c4e27dc5f182cf0cd219b45f54485890a190a5f1c9f702fe1de45f19319259d204e40983dd028647ca967c2d1180a44b450b4be38c4e30148968b088ef305fc3138c0519ea27dc3bc8bdba2664b9a3bcc56913ee1bac1df8355068a05fc31286270c261c1c97682cf0ef22f345e48bd90a0a118433f80ab020220340ec91c515623f8c5e5477993ee4bb416787070af21bac1df8355068a05fc3128627259e3f8c3348be317b62f84282832f8cfe02ac1748101101a07043bc832ea59f27dc97682cf0e0e15e437583bf06aa0d140bf86250c4e19a45f18bdb259e2ada98cd13302fd4bb64fb817f180a189c976913325dd4bb60bf8c0513ee44cc313866925d94c5e3348b0ea5cf4b9c16d82cf14814b9e58682d114352e5e3368b8f8cd22d3a4fbc17f0c4e27dc9738c05171e4bac89a8b82971f1bac0bf83bf06aa0ef44fb92e7073e189c98b85a905f216946028225181e2dbc5c78b97041a0ba47645317980a303c57b4a5d94ba2f1a98ac66d24f1430e09690c2a62719fc94cc707253127de0bf862719ea1bac9878c05077a0e149739067073e44cc4fb40a78e0e1404336857d014e2dda4fbd2e925d628a44fb812d218e05ec51282d515d927de4fb8a88a5cf05fc3138cf5180a44cc97492fd25cd4c462308a26945328a416a8af0a5cf4b9c57e530f96d62dcc3368b68a5b74b6c2bf52fba5f6190a861c46109fe07642a390c2a61b0244139530b9cea2b947eb53078a6a072c2774ef785224c1a73acef71ce92f8e5f1846117e11e060a18780a6074c0c5f493098ce20022983cef104f63ada982c6690cce2c5a981c6690cce2f3a5ebcbd7237d1e061ee86850f013bde13d82911ded4c065728273012203fa82ed05d1d9d4bfe1178d7ea5fb19a43338b7ca59f076496752fb890605fa97cceb5045e3b5287dd12721f54aee11b823d1cd9361613d8d849fb33f6495d4e2d84b638b297bc7070b094bd65d68b9b0a8e05ec861d0c30afd4bce00e801701cd0d0e0aa8342a5e308f470a52efa5de0b6c1678a34a5df282c1688afea5db2c3c1688a1ca5d7288457482d516d14ba657d8a3105aa)))) (q (q (q (ReplayFast.packedGroup 6 0x12f4709530b83d6079c1554239847235d46c782311afd08e69858239047e39b2985ce9504663b2a983c5c91d894c062e585d11f114bfe2ef82269ac74bfc6b084b91ac54bfe26784bd1b254bf63258674a5eb364474e82331d994bae97489c109ea273a974c4fd0a0626ca96ed2ab170e04142bb8ad696ab14440a584ee96a32d5427e850516a14b66466846d11a14b3672484011acd4aee6c192cd1ddd49b66c8926d1e9d4aa67f38170a24307b495d4dbb853a44826dccdb907ee36ea8a8c65b2551452e2f6828b010645440525023a0460a446f9828f20451ede3db914a86cf0d9c0b54ee79bc60a7474e4de59bca3b9c1418e9ea5ab1bd42ee815319c94b461fb8deca59b1004774517f816245fa171c28305c51e3e3c78788a2fb045c32e478ba10a1e2c1b74c6398c645f464e425f8bb6097a04dc1cb03a2026c7f34e1b8df217dc13b8e1b012207527f0cfe106dd4b1616c8be4a3e713c48f952bba03e009a875c257049e01e411546298df218a4875822a94ef29dc2c152a98242129a953c5570da14a7656b84eea5071c0c90452578cd219b4538506d875241b2922c1db0e0e11bc080520d88c24c4a8f9cd31085e416a8f1c6f10dea4c1a8e0c483086946de09082ec84bf015c12f4bd78a922f5a80fc6f90232407a8ccc0db08fa040a70dc0951c35443e8878406a3270ebc801518b9b3a18ec6d3510381b6115a314c0650c5143fe7d68da307f63e52828cfad0c763f0a565cacb1d7d41367a784031b21386e2fb82769b0b02fc07f4d77803a0bf2672c5dd07d12f6e0f581e70559229e4538bdb13c9229e28288a6981b030c0834bdb89f2273a453c4fd13910dfe157837f04ed06960ec81a48c531bc437c86eb21fd14266d28f9707ee3e1a26dc6f90dd6255c31484db114e18bc1de83bf06aa05745988ba3253a016c284803f0101142637580a70a120efa5dbc08b01120752284c69d1fb1136e31489570dd6229c31886270c5e18ac1de83bf06aa136c2848bdb176e05b48d981d120a20b145d0804b23c642925dbc95702fe1bac45383bf04060ef40b08ba3176d2f6e6068228976f35c405344db92ae136a5d1c6f9057e0b049064b53801600340734a11942e11845084b01823a0dcc17b4ad780c60fb2453c9570c52136c0538a090c422b940bf82031ae1136e053817f040646220e3c67d07ba071c26d4629914e18a437583bf02d2440a464c169211d229e314919912ae05fc464904d2326029c06a88a71ae1232624081068c7b36146bb462982fe255c31488c900f608145db863c919305fc4ab86290c6a029c16e86f90dd6080c31e80d9166603fc05e80b1160223245d18ad69603029c37c86eb119e2b5e1de8fe715ae0752464c0d90dd605fc4ab8203014e23247fa83bd15af4a7415f8d709193036407f8b330c561bac0bf89570406029c16e86f9077e0ef446484fb1ae2096415f929d0c9207540b08fe71d7e22ec1488e1a9193029c37c88c91fce35c494881d48c7b255c05382dd05a61bac3098b0d161211b41df83550a0a0d14580863d04fe0a448c593031ced229e2fb82728ebf045c56b463385d2229a314c957226618cc5db8957014e470496e86eb077e05a41aa80a702fe01ec10280770a0a2f6c3af862926151d7e30986f5239e45ac5a94633a26618cc06c810501fe10b405e80b119ca18bc4ab86eb0ebe0ef2672c17f12ae080c0538d71057e2ccc06c86f90dd60efc1de929d03aa05847f38ce511a607c44aa4633814e255c0bf82030c6616bc8db4b5396162d045a9876f165118ce4ab817f040618ca8e0cb5d059e2fb2319c0a70c6618a48dbd3011ae118ce31985f71ae12d565af84f916a9458e93292a8a27702540ea4d719ae209ec1488ef8a1ff428c11550c788be43b2846c6690cce2aea3a2c549227642343c482970e8a43fa846c39522763f867f091bea00715a48468d549d2f152496a919a9bbb07c47554bb583b205ec92b878b06d12ebe0248610974f3a5c6ee4ba58de21bac3694ba393da0b7446c4b9583d607a40f6916296f34b3416e92d096074b1496c40a799ea029a52ec5dd254d28a623793108eff00641f6476f81a611843c04485841a35fa15dd2bb25fe35d2053c76f0576431c5e180a7180a121497447798c46189437586f50a1635cc2c892830ef11dbe15d876f090a029c3b78c050576423c1aa862302fe0894101877f0cda4baa3bfcb6b14522bc45c591b7041a4aec0b48d7e8edf431c5d590c716050d9e8f98172849b07a40f3824c865b126c32e42bba61e189437582bb177e2eb45d184ff00122eb41de8367155a419c196436780122eb41c281d9025a29741cf846125e90cb63388bc685770aec83392fc85774c3c3bf8c050dd60efc05383bd0c4a184c28182bb0cda2a8215dc355068a19b45c18b6916f62ba45bb85690e0e42c41d980d3041a19fc3f187df0cce1dec3b787ef248a0cb415d836716f11dfe37583bf06aa3014053861317522dac5788b8b16fa15a438383b3041a19fc5d290671fc62ebc5ca86ad0efd2e960538b6b0dd60efc1aa8625173a034c0bf86230c422ed41a283bd154a14140ec8b8b0cfe029c5b583b30e0e15a45be83850de2184c37a8669175e0e7c5ca817b0f0e0ba48e09171174e16045d285370936400c32e530fa18e4bee5e18b0317554bbe2d885b70c65) (ReplayFast.packedGroup 6 0x320c238919914e51f062b5856d0ade400462847bd8ade15b42b485550832314a390c7bd084a10a4390850b0ade15ac2b48c5b1976117c0788a7901b6040a3dec50b0e4215ac2b48c6d0802133c25c87bd09ba4d6c65547bd87e6348a390c56f0ad215542ad8419189631843388c0a8c8b1c3432246a7821240222f9c049019516362648d44882f012c7f743e38ade15ac04385f3082d0f5e3e08d530ba616a42d385c50b4a15ac2b4845f19ce0f5c6a3840507f232bc691804524ca1a9c21284191a9a1b142608c7318da1c3c2c643d78ba6339c2d485a70b8a15bc2b683d70d4e109c2128cc51a9a0a7401a87bd0d8a34fc67987510eb21d5439087310fb61fdc530860f0c1a13342ce847119aa02948e9800507c6348a679d22d2052335418a81671a011a9e22f8d2f0bd6103c3d787ab0f3a1d6c3df87d90fea4d7c68493651a7e1a9c6a684370d8a29847fe84cd04f20a1466a8cf31d46446468d46a7886233143539360a6cb15ac2b6864b0f7a124c24c8d4d097a042491e8cd48fab103c3ea8a60a6c7114456b5361a45a4d82353c035245a1a9c66a81b51a114d867f58cd4a6bf0a6c7fb535d85ca19c481453578ade15ac9ab4a618ad615a49ae44938ad615b432584928f83169468c840107fe0fcc6578d471a4647a426e8d3f0ada192c2b584b909261f0439f816502d23354680803b14c144060b28cca8f7b15ac2b6864b096a44043de8492a20315ac2b486c5096a1532047c08f004d20162b5856d0972192c8808804a6bb1b142a6535b82ca333a880d10109254d66044808f1ff5103e2b7856b0bd6103a9abc08508211f563ce87d4a6ab045c01344a38a46129c251868b22d54d4e03b81709fe717ac20a405180a23fca3b6c50d0ed94d3e38485828e9f078c3a7465587524a5c26d8654991f010c02e8c8e9f9701a49a74e219f9608aa704ce09063e0c2c7104a39947235d29a8c16721a54d3e2f283eca69b195c5328b22a6971a3c276515f86ee457a704ce09061a39fa9a0d34108fe416a9a4c65505f119ce2e78672a68f4d144e289f30cda25829a2c65713824d0e3348942a6834cbc313871b0b0e1912997c47f21b9472616480e10451195e33393088ca7195c32986faa26f1a2c37d865709dd3cfe23f86469e5f3cfc25c8f2ea23f0d6c84c5005a44240148c14e6f8e12076c23985849c033804737476d8d0e13b22a8c4cd20221f5c2a8469587d233942c5c5e10df5061680d86950b161dc40c2876d0e3a472280dc71d234129965cb8bd08e2b092c83d45f58b4a081a2c5c5610d2a07340dd8a651a6106162b086950b1604ec09e85f50e2a162c997815b0a1615842fa81eb027a1a542b8915303aa06240c281a92686099c99b8ba32106406c88f841d268a0aca841d157059618c4672471583d64cdc86c450f8e2a143c2c84ba3827a04ec86c81d5030a01ba2fac58b0bea29960b3908e8beb162c09e813b0d2a15842c886eb266e470c89b458ba68218c42b08695037606140c485f50b16420c532816b0a1e2e8c26d81cd058a0ab41229345a0f610e25d1d3410ac21a5453281bf074e2e8a9a0c5610d2a06ec0c28187039a06fc1649341074e4d0e84a82750b4e3fbc21c53418ac21a54532858b02d606ec0c38185039a0b2c164800b0e3a4684805835504ea16bc114501b88ea45ea2c5c5710b16055c9a0818520354d062b0858b02ca1644375813d02761a5499b933fa386009c86c805d0595162e2b0858b2236164299ecf8123592f465e88008a2e708bc11d8eca8b171a542b081bb039a1dc40c28189030e299437582cb059201742c5858f02de11d41248081008a45cc84a84388b171bac285858b267a455c133845b083a10da166c1e905994cf684a82750b4e0f6421c533b802200640404bbb977611c42318a48a23f01e488f517384ce45ca99cc48b07ba3e4299bc3cf079610e299ac14902d54cce23a84588d2b44a434a47c98f921ee40e35331879e0f2c219532f8ac234c23bfc5b50efd1a562b086951a614cb62d88ad6a657020402c805f08b50a261448e9c8d2b1db4287850b0192030405a857116e2136c38e8fe320d6423c0d981ad1cd60d540b081d501c24cac13a85af0b6e17ec34a86faa6572dc41638d71045216c417c90d3265328845c282e115d1372630b8dc8a643017c040435783ae0e5405183569d7703240df41398a1e1c542ca41338ba212ec0869008800704e40018132992b08f49034b4f9d762d3c29d8b4695bf325464f854315bd4c1e5b08543152d3aee2a38ebaa53f3cf479883f31e650bce08c82f2904714e441152638ba24c1a4adc61f12b5127e345849ea40f172c9034ff98d263fe284fc5e5253d0e961d2909e92b301dc4ac4e718bbe498a6f2c2351db1372e07e8642983736c46f2428398364c846f982831d6d36de07e82b29b6336dc14f8289053636c26dbce711b6e0a146e54e71853a39c27c6cf7b07ea3e32993c05f239d4c960ae81d488fb11f42ca532387ea0ffc7c647d78fae1e52397c72f15f1379e25e8de6a643306c778531f8bbe08923a7c5f30e9e1fa2739cb512121306e7398285183539ce6de828b1ce539c6145829f1ce11cbe3978aeea63b4a140b8504da09a3d92989d28502d947de04391f69cbb131c26084af1cb94c3e37c811b21353aee29c8a948e9b015c3a64e139d76)) (q (ReplayFast.packedGroup 6 0x15f43ef87b1267a2cea9b6c14b19f216c4843811b094d4dae0ec853d21894d9e38e906b0a16164481a86cd0df540d60a5807b0df63fd467c907526ce40d287ed087093a43f259dcb3b12b62c12964c505221d44562a481d9222945ce23c8ad48bf717ec1bb8276a20b45cc9649104a6d31e7421e84129b8b37141178dc0a6cf3fd437d818f20e94d966498e83162d4c9e3129326a6c3285c16c8b08a60300fc00e801f011d195608e802687731c441998655077149be58b82e114952c0e2b2843a941b2c0c50650f98dd20efa19cc33921f11976373865c8a3f147c2b24fe18e0615247f0462b945e49bc5de426d84da18ac884510b968211a45ae408f80be0f34013808f2215498e98092631d4d4d7e1d383b6a6b73dec31d8f88a6ab11cc3005305985a4bde64e8669193d49ce5d1816e9f9f3f3c7ad522b961a0b6450d51e388a210d2796c4af1e5946662608e46a2f30a8434e5177898612e46fa514d9f6609fc777513b9d8a08bc76e473b852a1cea890c4c71c910c1670a83051d11447e753822f1d9d3abe757822f1da53cfe2db8f3ea21702247fd5105a2e63a52878c6e9245543be8209018a1870364165468782961a1c28684eaa17305f4614440788da101a82ac1db25ed40be38690e686871a4c1a1500987523db63348a9c9e7f099c8494e1f888e29f26ebc4471f95373e185831b063e387a6e6c689223d370e0bd838f0345162638b85889a931c441d591789853076429e934f1852146a6a3c00d007e010c7ff4d3f8992495252dc2b7248515d601d8a5a86db0ea41de436b8aea4532195c3a92291082e24e84ee83870ba43f187df0ef61e141b6836b03860964195820b058d1c6677d80088d071c6479f46818f0a1524356817b06de0e3c8e291bf201e466c34086831d71348e12c836a9a13044409f815b21dd07ee2e781fa9a030eb41de4cf380824d52197c5050e1211b419747218e4211bc2368a6c8a3b160c614851c995f11dc3234c9788d24212644c3a92139321e83b9038990b036493582c903aa18bc95f4c8384de024489d4c538b96314a632d3051645317e8a882ec8f03118c30b87808503370c1408dce98b7430c27581d5022e46aa629c035053a314a605cc0b1ed90bfe7f382fe859b07ac1664c578ac2163a623c7630371203685c8640866300cc0cc80a8841b49cc3ac41c1808248a40d5901282031414383834b041a02ac080880d03820cc23a6c1e10e992cf62e78b3d25f9302e25c8f8e892f043425e864b092d165e60585990b2e084e1098260981707dc60587510b3a1d941304c0b9bae07da53ac71b0c81294e84f80e51f95279e29f88108dc3150437046dd8a8245dc882881089b31b7436d848b09b2146c3e2c7cf0f8926e631786fa9297076488544538ab6316a0c8c19108a5023e01f808e8f7b0e9c8a4472198ea11c4535458986c20eea229c18d004d0f5e2c484531a8e10141eb83d9195d1aee27484e703a21bd422d45a38dd216522c4c4531a8e0ffc68c44538ad615a439084530ada32044dc8c270cda143464b449b88aa115c37a81d109dd114e60587210b120f5c2b685690936114c1e886bb0b4632344f38c468b47302c2c4845f0f7a156c2d147bd8b12302c390849b08a61aec312862d0ada15a422f84dd23d6322423892dd14e91aee2b6856908be3fec22a81cd09ba294c64644538936302c390858907ae15a422f894b0d760f342298ffb0f7a07344f386b30a69114e2c486f10a6a117c60587210936252c35d845307ce139462b856918be11c42ad8a8113ce320a62fc58918161894390849b08be315c2b4855b193d252e22f8c570ada15a42ad8c8c893726e4390856d0ad219c460f85890936117c1eb87211372302c33885690d760f3462f894b0f79317e39089b91816199c22f858909361aec3788c650a6a114c1f384e50ce215a42388c5f1296320e0c68191079a009c05e8cf920a9319631285690a1a327262fc5690a1a29fa24dc45f07ae162439089b9181619c42b483d118b2137424d8455220618946a4886908e2278262cc56d0ad2307a2d1c45508ae1bc42d14c578a5a14bc3788dcc98a747bc8144bfd83262ff2605c721137215a42b7856d18a614346058c5e98a3156c2964ac98ad615a463649b98e4215ac2b48c6d0e4215bc2b48c4b08be0f5c2c48721159215a46288455079a26e43de4c518c4a1bc437a845f07ae16243908ac90ad226e44dd8c751a9211c424d8a6b23c614d432e80db07ce064489080bd20aa0f6421a4c4789363522564c7210ada15a4633472199e6142c39085550ad615b4642855f18ca199c64347218a161c8422f8ac90a1615bc2b68c470ade15b462b8667190631623dec4551ff613741f281cd0d6e14d235dd1e308a91ade35b86bb0b8516262b7856d0f7a314420c85891a02315c2b48c53190631643338c469a0315b42b4856f18a633ce22f81388f7b314420c858907ae142c2b785690f7a312a605c66d1815320e387902e98a31624390850b0b120f5c2b585690f7a31b2539cc970cda309a3e0c0db08b51ef66a684c9099a34648e68cd48e4315ac2b6856908be32043908c830e32164a390c56d0ad6117c3908c8518ca15ac2b4856d1902199c8768c868e4315ac2b4856d190243c42388a728b1315bc2b5856d0ad2117c39084290f7a314464085890f82) (ReplayFast.packedGroup 6 0x8168ab915d15a9055631d878a811f00a41b4808f171a017c1ed815522ba0ee456a83ed239e07340e880d90b6217841638c23001e00fc02080450672098c17e806d19ea101c38e8a6321a60812203c5b11a9e098c2d789b922361afc27585210a5210e219ccb8d00be00a41dc80d9039a308c020803f001e45748e782c707da17842d880dd06d22f1c17d83391372457c1de43398e3a121c53190231d062ba20aac029171a017c5298fcb1fca05dc23e815501020034007840709120d5419c90d089133f2c20c844708fa455c3da848906aa4342244c333076e3fd41d38194880f00a41b4808f02aa3f947e5806d07b61164999845f19ea0d541df871114ca081658e8a0b163e00240ed820482ab455c7f2847d00523f2c0bb8e7114a607a45c6805f079a0552182ce3f063e3a7a17fc31b060905560aa82ff00f640347fa8169012a195486843b9a2ba473c165436980864c8406c907921ee1694932817705464c52047c029011e3f2c0bb825922ae3f940aa847d14a607a45c683db079a12240b490d103aa0ce40ba811d012a4554173850b0a1a05a4278806d22360edc1dc86fd070a17a4203872106d232743338c9e86d31e3c1b487890fce467a3c7c1db188a11bc96447219506199c542440785ce0b842038a7f0cce2a02203c38508da101c3cf87a30f0a1f941b4923f0a8a297a2f4c5e905c229ac52c84070f1e0da22f4c72118ea29b463d81db2591122604791571fca055423e80291f9605dc7388a53171a017c1e684eb05fe02040208c9a85ff01ec0ea811b012a4cfa047c029171a017c8ae910515aa0fb48e785b10bc20b2c0e680d91846003c0b4908722ba023c24384a70aaa34c2047d2f914c649842c7402980be427c047808105fe2c845048b71008600fc6e2802922760acc1568489073647e42d785e91d5e4994170843d20091f762828c168bd309e40218045007e371489d9263055a351c8fc85e90b5e3abc3059265010a4da43fa42ff99ea023c17f922b16422d8a17fc08f05fe136c53a8b708d27194c2534683a56a0de483a45278742439217fc05f011e0204021803f05fe11ee1d382b285ff427c0478bc71a9e017c040800f001a2e3417f87dd16a60e6c349868303ae2d845878b39165a2c8c38e83b305b2033c0bd82e90692446c5b291711a624c9c23d852716ad2d4e8a4906b26c22d72293c3ed16a63fd42f081950a4e1bea341c08f05fe1f743348b1d15fe0b643418b1e978f05241aa895988fa0d02341d3270d051f766a78a1d0cd2282a17fc08f1a9e01b41ed895905fe11b422f8a19264e1f724accd4f00da0f6c590846f12b12dbe22691e296434c9c53a495983b6081495c4693a0122a3217fca1d141627d430082ff141e28641cd91488913010c159839b1a8d11f62f0869323d1023e8998489011e25645e38b2116de11f46a78bf117db19a45e94b6f88fa2dbc16e8bec978f023c16782d712b21224899847d16422ef46a78c9f0cd230b2590c08f12b2427c590850520f22e6e8828b4b82d22c9a590cced09112b9e1aa90b6820319fc0804959811e12248998cf512b22fcc1678ced178525662448cf5011e0b7416b8ced16e511f638e911b08f910a680981ba811f122423c808e85ff0764102c7092591023e24480db226601ec67a909f171a017c1e6810312b20fbc2da85dd011e3fec98080db0206030c0a285b50b4a036c081807b164208140ea82ff031610a486e8b5115ce1c445a58169075a0eda5a5d0511cea2be2573d0dd223641445738b6292b3122406d8103226633d484f89590dd21bd427185952602445c5908ae7161a2d8c1698afa95cf2b9c59dcb1f0cda2d2a573d051202e141458449598296122406d8103226601ec84f8b8d00be0f3459d89590b4e16b47fa8bb7004e062c8fe80c3249e45345734b3b81b63fd40a58103176e2e6c04e807b25b233e43b180270236062c84384f102d2446c1db86fd0dd60e147fd91f916762f0654c8b5d231a2d6259dc46d202e2c224acc14b0912036c081807b171a017c1e68bb712b2046c01392511165256687b908702ca05a41ec8eb51f52396479e8f7b062604ca244d09f22662b5402f83ed0b4a16bc2f0848901f603dc06a83cd0efe01ec8d58b3b039a16c40a58b8d21ee2e6c4ac8bc1178e05940b484dd1ff20edc09182f907360dc47ec924f15cd2f1e5cd814b00f6421c62d812107b24d94741905317712f062368c4097733de42678e549737142c82d495996ba2cfc584846305a6493c57b82771a9e0e6c5b08b1d12b248d41c98f5a967743dc882816921f9122602f83ed0bc2473c56a877f226633d484f8b8d079a2cec9b38bc10b4a052c03d90f71fea33e488281750ec640dc0b49087164e122408d8027176e063c081845f19262e6c38886fb0d523f642828bb9178630a45564b9b9fb214140048b9b178e18045564c93829601ec0b490870236009c5db8d4f05520ed481a4bc18b4a052c03d8bc121ee117c882810302d22edc8c890869783169403d8ff5206e43dc97c910501fa37145e08d4f1fb24b8c5de4bc1a06a0ed41548fd317062f045df4b3b80be0fb42f085a515aa052c8e7877f226601ec67a8b8d07b60f347fa8cf90ec64d9c9b684f102ca13741ec911b0dfa1c442b28c9316762d3e5af8b610cce2d2259dcb4f1675324e99e8c929677))) (q (q (ReplayFast.packedGroup 6 0x19fc5c6900f0dca186c75c43958762432c0eb863f0e8e1d240a08143072a006c19085b3045216ac00982070036020415d88c711824c6c45d4841803616ac00988dd040e020415d483d99ea050c0a087e7128e19a44e747e7879a0f4428584e8872b1e1c1ca83cd07a244a480582db13911e1e1e683d113a6160e16d900a872b0f341e88c05201638fc37484ef128e18044c242db8dd213ba0d1c1a3121a16cc2dc85ab0b7a33d45f1866911c9068e16e863f03464d041ca858305b6233a2c1c0a3032e008400980cb03ae14dc2c180d108d21e1c86b80a307960f346dc8291178d1e1e53b82db0e0623722c1c2db11890e5660281a385ba065c0108013019614dc31f878705be028c0cb83cf07a226a44f887e7072a068c4ec8bfd0b06263c4f186ad222a09fc3c541a383ae05f40d190490fc232c489489e28f0f1e1c16e47e787960f3c22f84348f0f0b7c16d88d2866f065c0f180210026353c06583371936435c01085b9192609d47ec433785ba40bc388900b066d1a0638883be88830ea483542dd85ba21ac22086810ac220f2340c84520d616ac01085b90026065c0658cd710ee0e7c13a8fed1fb1160e38e8d0088830b74435906b075234d216ec2dd227e21ba16ec2dd19ea21ca16ec7090a6e110441e81d90c7e216c23385830fce185c2b783cd07a21e1c42b83af05ba211434087f10cfe19f4400c85305da218a340c6ad1a9e21da16ec78710ae0ebc3848537088220f40ec863f10b6119c2c187e1100e41243f387df0c2e15bc15a83c105ba210457188530d0219fc43b87f10ab61ac44334787888220f4865884507a20f3c5fe886702fa213c1c8880110bd1106220878710e530e638385050af91e1e8338ca510ed11068ca85ab0026081c38b80210b7246847f183bd108a09d40db8fd883c7078c61c836910a634d467a88730cfe30e49a0886b0e0e18fc42d856f0b7a00941e683cf20ce33b441e88670a7a45241c29297073e213c42b82e90f0e3c542208f189a6b21dc66bccf510e63296334884e988b0f2c1e88fbf1f6e12cc7c24c398c7e217c437885b08c60f2c1e683d113120f7443191a7090e3ea47bd84b31f5d26261e583cd07a23e5c7b884b31f25195604090a483c719540f1497192e2279438489ec92e31c1438389e28cb30eac84e4655a0ce0b0e67a934683c7078c31f913f090e4cc20f1d3370042004c0658def03c6432c2de8025003616e41e583cd20d60a9415383a9010234d40ca86bf058623746a388ca83c744a4865809d0caa25c40f186591a9e265232cd0850fc24124652919b19ae26220f1c65515c6075c0bd81e3188a0e24723853d19ae44343a090490f0a1f8461c858312e61c1c313865912e9391e1e783d11a9e277c80586e70a593116622853d12c233b44a44c45988a32961c2912a988b05ec0eb8ca520921f842c186fd2015078e0bd8279078231141c790850f16180488681e30c3925c657181d7219602744c589711a9e27a46228dc30e821e148d282e9129919561e583cf0ca938fe2348473135137be0108013266e032c6f78cf5115137be6a788ad0cd222126f5c88905da22626a3c5430a110b0e00d85b3002615c4847871d01020aec1148335058534d61e783d122c214b40e686f1059134561c78fe0866f22c4170890485870cdc1614ced879e0f449134989931205d48b04c9da10a180430e4c9b8e22402a649c71118b70e7c1de4c45988a2214628c669232a22a2622c549129a19a48ca89e4913f227c2a585491375227e44a8545113d310624384349853052c2744bc787960f346f78dea940711fc998474f804a0f2c00983d1027e4cf2330c6ad075e1c0430b846b01a215bc2a58dc314061d0430287850f621fbc330836f217e34e42ec874e8ab315644794b8d871e46fa3dac3cf07a21acc62846878aba23ca31fc631079a0f3c072845c8a2f4cbc3da8517164218fc3438b8d0a222cb25c6c3cb079a0f445c68d97101a12e41fb8f90965b0f2c1e88b2c971b2d4c0b281630d452d4e1e583d10daa3dfc25e8e468dab0f447dd84bb1cc91a1e36a83d10d0e4d1a596cfb509723e0a590c3d109fe140c27a89e50d0e272236ac70d0daa1bc43204a6d87960f447da8f83097639824dcc0c9266d18fe479863f13aa14fc83389e88c7f23cc2a2853920ce277a28bd32f0f6a0f3c1e8889f0a2e151429c88ad244e227228bd32f113e1ed44dc883d08de076c27f83cd079e0f442bf87df0c7e3eac69a8f9b1f4e3e2c28b889114bf189422a463f8f6a297c997889f137220f40ed84ff08de15fc3f28735004a004c1e683d10c7e3e4425d813f1c9918fe23b889101a2227c23781db07960f3c1fb863f01e9297e997889f0f6a26e441e81db09fe11bc2bf87df07960f341e783d11f063dfc7b78f751a2a145c23b88908a2f227c2b483cd079e0f441ee844111320bb4286888911522d54383867f0dde1fbc2968517113929663778b5493730f2c1e78483086523ce0c49160901b0f2c7c347b5912a1e8e99b91490182217c064879f937e0b7c479478f81ca1b62390cfd50779195622f84328bd325ac17689b28a5316942d8880c891305ec0ec870709f635543ef87e10f0a412481e830d034111f61ad9144880f3f948ae43698e360ce61aa83be811f023c5af85031691023e28284ff169900a6014913f011d) (ReplayFast.packedGroup 6 0x3e8407585c91f8503ae0e080eb10063f0c0ef824706a20f7c3fd8799025249521efd253204e0b640d18cf5122219a449643518bd60704042803707820f341e880a5200a1cb4399879d0f363fcc92a8fb71f2a3b64246848f07be1d320efc7e701d5070607585ab0026081c0758803049637e44448f6501d616ac84040eb8956221407581c11f5a10bc6fc41c1879a077a075cebf079e3e8444285d110f60fcc01b80eb0956200c00d8013010a0d44116808101d20294399879b24aa1c9c0b18cfd1e7603ec0e04351910a174401b88030f621d643cc925506a2058c393435181d63d121a7cfad03bf0fcc7ca412987a212e47db40eb868a22240ef80eb1d7e166c0ef8885007a08ec0fb87510eb21cc43cc859b110a0f543ce85a10b3e2214255853707820f341e8864b1f1e0fcc7d2842f1bea02142098415015202941f0817d0d5e146c0eb871f0fa604a486041df910a12ac1e78ead1eaa174401e823b03ee1d643cc83d5109e2102075c34f068a222444284ab07823afc0ef85d1007a08ec0fb87510eb21e743f687310f3203ac1e583cd07a20f541a883f318150d461e883d506a210bc25c8fa486a30f448bb40eb910a12ac29b83cd07a2021405480a5082a104c0eb846501d605f41ef861b088a3e3c3d9920b25110d3e2f58ec10bd60d4418a834e86a30f447dc434f86a2001c442823b007a16640fb87570f061d443ce85ef0be217ac25585371a4a123c208856f069d0d46442803d0b3208ec0fb87510f7612ac29b85eb0be217bc3ab878309320d3e44f88b1068a222400d85b303460d441a7867f06420efc3f9822b0e22201c365824f11b922c61a286fd077d12662b6856b0931227e1d8834e91130e141db488587963e12435c163076d12ae1e583cf07a23efc2558f731efa1454622887e89573efc1e884ab09663eda255c0130036200c2558081045a3afc422c5d114ad12ae7df880307960f341e783d101d221ac7528ead1d5212ac1f98eb101fa36fc01b8085014a1ccc3cd884524a921fe1e783d1136e33b4479852d138a1b9c2c8889e90d721ac6228f4507963e142e8803d07aa08ec889487b879a3e52435c803079a0f440b1886b1f1e202c725486b879a0f44401815d09d2311403f88c713660f744cc863f21aa2d2a429c30b1e01213e0128013247921162e48ec090830f3c1e88f9f0976394241ec02f0b96480c0fb48218e063a5a401c3cb079a42423f3c5ab0026081a3d8c5d103ed1e2630c8617135618fc4964787874e1622393c3cb07a2433a37cc97905da274a145c28b0c39071e230857f0fbe1ec43f187c703460f341e887110f6a1be449189db0c3e071c4e382ed12de040480588ca8df31c442bc801b0796004c1e6817d0df229d424390a52016020237cc71108c2068c6a7877d0df224a4470892d0c2e200c14b829525b51be6230857f0fbe1ec44ad83dd0df21c9a3bec71114791c9e1e683d113da273417689730202402c46946f985a60efc47b8909068a483447445c18796158c060843a8aaf11dc19b44d589aa146a19bc3cd079e297a19ac14b0fcd0b0e23c91028347068c16142a981860aa2175c35d00fe095a16ec355072a0dc41db41b799ea136a0d1c1b703461ed4832839f004216e46a7827522121be406c91310e220efc01285b3032a0754805833483c7155c67641b7836e068a0e1c3cb079e03042b18438836f03642de8025004216e40db919d03860bec2e08721232a078a0e1c1b7004216e4571904303860e740f1c27509b644220e1c0d9004206dc8ce801b0b7216cc1de83b70dd61eb4884872104e906de2d9935f06aa03648d08d8526be1bac59882ca8347078c16e81a305d644fc19b81b712aa070c17088ba83870b740db89550a6e419c8ca8961001219fc0e182df11c9070e380863f127a185c2b790cb203624e44a691c50fbe418a0dbc2dd0a6e0f3c1e881b70ac21c9c86583a726be419c8d083450dce1bac38b921d038644ac46e41c38cd227b44f289911886418c1c581c28e4f06dc39388b120ce4654486866912111c861ce87208e4f158c16e82df13e2234c4df91950cce27b20dbc561064208b42d58013040e16f401282fb0e4e06dc2b18efb06c24d1a393c63f07960f3c620433785ba44fc451833705c221ea372c16321a50cde1ae88850b5600842dc801318a222b46498c8904ea3fb443f80cb1fb10bae0d181e305ba16ac01085b900260bac19b86e50efa06dc1ce83a704ea3fb47ec87268efb0d544bc89370b1219a44ba472786aa23a2372d35f0b56004c7f685bd004a00842dc83b7036e0e7413a82fd1fb20e5447443378b7a0094444835523720cdc865833985fa0e5219bc8a305be21fa175c71120ce0ce444441a383c60cdc16e863f034603444d78cf5127a19a44d541a38346432c16e853705d616f401282fd072a25e449b867112d50e561aa814921f20cfa175c63f072a432c175817b132a33d43724395879a0f442b4856d0ade26944ce850b18510bae19090cb03ae18fc00d85b3072a1fac67a82eb0282050c393878704522102393ccf5107a1c9c334893d192e2532393c9e5192e26aa372c9390cd22642175c3b10e4e07243a0877d0f120bac4ca8939072641cc4c042eb85d625844f9834924b90bae41083b10c7e0ad41e086ad071e370c1b791a505d20bac49e80090dfe)) (q (ReplayFast.packedGroup 6 0x50607a8319079a0f444b88141137e278c4ec88230a722734176828b082615f43f1880f034624a4388861f13520b0c437827111a60d741b68659120a25542d088a288270f341e783d108be126c2cd428b879a0f4441189cd05da25cc33f86b10ad214e41d7831920061fbc45187df0afa206c22f81db0b8221ba0a0c971028226dc4ea831920ce22740ec854721621f84824931b129105060a080f5137619b44a641e389164b920a0c9710282078c161828b0c2e18640d1891a851725c407a83cd07a20a2c209867d0cfe17a2209c3af0632400c44a83c18ac60eac3d1428b92e205040f1828b08ce1ac42b583af01ea0c6429c857d0fbe1f843f790490cee0f042e083e103b24c6c19e43c186320f341e88b5506df200c07581290be10a2e16186b10ad60ebc07a83191332208c29c84d30cfe1fbc80187df112215f422f85c083c71ac42b583af01ea0f341e783d110be208c29c8863096e19fc0f187ef0fbe30e422f84670936216a0f1c6170c32216c31f884682830604358856b075e03d418c81db08e639bc3ef81410cfa331c0f14141863239bc3ef856b01ea0f341e8814113660bb44b5867f03c71fbc30b8619091e26620a0c56b088a0c6473787eb0fbe076c1e683d103c60dbc3f7867709de05043a480cf01a20a2a1b7c6170c320a2e269863f0825078e18c8e6f0fbe19fc3f78619034619b448840f5834624b40f189e50ad20f043ef80f512e227b43c4855906de1fbc33b8319079a0f44169828a86df0dbc4ed86b113221aac64989f28ab30ecc2b043c183c627944e0836f13b614e407a897113da0c64737857d10e6119c16189aa86df0dbc34388a886df27040f189e50f6a27cc1e883cf17fa264435683af01ea27b43c489710ad20c641e681d921620e3c3ef8bd70fde181c33b828b96aa03aa07ac1e313ca270441c831907820f3c1e8863501ea2ff43da899113e61c0c2ac855d11520764858838f02f61f7c5eb86711d2e1e14145836e8ab3078c4f280f50f6a27cc4e0854507a20f3c18c83cd0a5a296459640f58ab2078c4f289c113b614e42ab89ab06320f2c1e784330872117c241809d10e603440ed857f0fca1cd407a8073180a23622acc9db0ab2158c454817d03c627940ec89c10a72155c4d583190d5e1c9c004812d0d961d0482487cd0fc242c42bf86db0dc21f4421f86888d971c341e683d103420e1452c86d28d5f0094009813e8d130f2c1e684b91c81078e0f1855f0ab327cc98489c083c74cc44e081e313e61a244ed85591152152c2aa86a186320f2c1e88b2d16a605946cb880d07ee26220f1c1e313b61a2623a89ab13820c641e683d1066a273c1ee848b1f1e161c7c88541030a22a230dc34b248917c607e8fd68bdf255c22a45a18632028c1c882d103463244491459b88c211b44d44489871214f424445998e0e355223ec3cd07a219f423e4337866e11b44f84561834624b219ec3cd07a219f433f833c866f117c2308337135d09c618c82d704e225ca28dc56d0ad6271a279c48126610b0e1e683cf058513561c790cc89a70f341e8896705da267225bc3cd07a2200223ec67f0df1104e1e683d1122a0bb449043e1879a0f4433e867f1bd50f7e18c80eb025239d218cc4f108260f84278831925d646a44dd84f507bd0f8627c83de86330f8423e91f3063112ce2618f2c8957072c0b7431999ea0c6224cc45514c50c6618c857909e2104c453447d99ea229a208c3f51ea10c6625983190956126427e84b68633126418c85bd004a16ac00992410abe11f417d820706b21042255c4f5093313c420984aa86330c6424c84b3964226ea258c3610d4512b60d18924893313e4256448d85660ab41cd8276863312b418c855f05ce11f627a84fd0a6e27044e285610aaa42ac09c8499091a25ac240847f08ea05f435583b10286217c4df899903ae1c04068861708f912b61f083df87be2724255c9b30a06273c09c847f1366140c4e78139139a1204431844585b211121efc4ff13650c661f0831907be22644d9856116410f7e18c83df0956162425684f309ee2792256c589138213ec4dd44ab8ac2126627a8894891b13d44db431986320f8497444458346248218cc3e107be12ac24683df06321112247c63f123d0c660cb85bd004a004c83784ad027e0c641aa82fa8633123c18c8498895b1624004444587be065c25984ad004a004c4e08943027e1112256c02500260f4425884ad027e38e225bc589138112c61e583d1096213147a644b387960f341e88f4d09a63d2a246c3e107be1232255c589139d12362c488a688fb15ac0e4874b0fe21f3c26a43e189e2104a1efc4f1082612341ef85bd004a213c4d992e913820f84247831f0931111627885bd004a0f3423e82fb088a0fd47054499879a0f4474284d31d01123e1e683d11c4e134c711448d87be13c42468413128d123627885bd004a123417d84fd09f200244a6835b0d121a82246c445079a0f4427e83f51d023c4c6e985d10c9643a492a444587960f341e88f0f09a63c32209c3cd07a230a2208c4f122890f8617d84f108f90f7e01283cb00260f4491e8e4286a30a7474d433d926e0bb44a341df9006058c1e583d103be29b425b84cb1ef9077e1e583cf07a239147288e5b1cc21454259887e83831a2419e412981d609e42d580131fd903ae1e58f85079e) (q (ReplayFast.packedGroup 6 0x266c4bd81e3133d0ba6174837d110e222c44d889303c622aa1bec37d130e0eee4b1897f131a264c1d886850e021dda0e4c1d70392270c4ee86dd12bd07260bd83af03ae15bc3568701171a207c40c87b903921fbc26b8d3886fb079c0f58fd917b623e448588e711e2078e34281e285d326c44e8867112890aa637a92e682a7165421785bf0046079c2da81eb0aaa3f645ed84a702a6210c47388f111de23d427a9168841f0ea498541c183820df448b890f07120e2c107892e83e3079c0f582a88383243c1dd892f0cd224ac1b0890f077624bc334892b03e222041be891703da079c0f481c11df6244c1d382e911be46e449386071e0a0c5474543bb83e2083e833888083e30f044978711077e083c1e0892f121e0df448b81ed03ce07a41aa835d122622cc17483bb03e2237c1d48dcf02c64bd21ddc1ed03ce07a47018e6902c608dc6b5420f877624ac1e0892f121e19ac32f837d122e20c40f681e703d207ac0928127063e04ac18683171cfa38047348e7b07520d541ae88df1226083c45943bb83da079c48783bb063e0c3418b83611cf50eee487819706fa245c0f6802303ce07a4008813f06c2373448982e91c060c5470e437d83da07ac1e590bd06fa24bc37383bb121e19a41b0892a87970e7c49783c1921e19c448e41df8326077a1d2c013074a01dc8aa807121690e960098107020a035c038436f85e20e0a19bc70701550cd626e91568633011404042c3861619ca145c5410a96151c64c427189f23d920efc1ed03d61af41c141c78026074406f80e302e233cc0b741c39e9e0fdc6c841a387e6382a0a0c61f0edd04a6152915e81eb0fdc799401399ea004a012c481181900862aa86be80371e748fb40138026006c0ef8025268e00840a089e2804b0b0c010859b03be0c641e583cd07a200948528fad01d72d54374911a804b00940ef83cd07a203ac5aa86e918b64d1a075c31906dd00860ef80210b720f341e88483051603ac37a862716aa09cc1ef40eb8c8a4d1a012c2c3268e077c07a8981131622344be8547038d006e00981c3268d004e0ef8319079a0f44009801b01d61444176934701ea158c4dc827111d9006e13c8197268e0f2c1e785630866006c1d585168037077c9a380210b72121c31f81a30669004e0ef83190042004c00d851101d604a413c80cb1fad006e0ef9347004216e41e683cf07a20bb40a584ef0dd21bd437783370036121c31f845d066a0734012827307461b4a012c5bd004a2b0a00dc3a500360f2c00983cd0ca90e961e683d10296160a19bc3cd07a2052c8d884ee83bf4d1c0ef934701ea44d42af847f030a1d3c4c0885f22861e7a19ac0f5131e246416c885684e316f401282fb0749068e1399096828316f42d585b90b66353c47e82d3095903d60a080f503464d0a0f1c1e30f8a279a0d1c2710283050419a88ad0d0e050419a88ad034606144f441a38282277c2b58335115a0f8407a847d138a0ebc3838539066e1f7c3f781a3078224c219bc70706320cdc2be43e1879e0f4435486b1243a277a19ad345028203d419a89e903b20c6438383af138a0f842c087e120924c6c4b043c18c3e18644d7855713e10cd607a83af02824d144e283e102f6104c1e0870513e2280c2aa89df066a0c6426c814306d225e2209c3cf07a21aa43588bb113bd0f0607a83af02824d144e283e108fa0f341e783d1082626bc31f855708ea350449889f10936146c4ef86190782274a209c0f5075e05049a289c507c211f420989f1140615544ef8445268224c2222c56f075e187c3f887a50889104e2b780f5075e05049a289c507c211f430b87f10f4a104c43b84f30aaa277c222c811066b0cd44e944138ade03d40a0934508fa0ebc30b87f10f72034419a90f313a50f8623e8319079a0f3c1e885370a82151c4ef89e922c214b46a084f31406072c37786a9135e21dc4f884ef0ade185c235870513a61f243f8433da2b204d2138c66701e905063da8141067a44d423f827110be353c3cf43c1a5da2042138c14104e20f042af85410d410f061e081410abe0f840c2889511320f744c443e1866a05021e0c33d02820f0423a818511210f06138814106320f2c1e683cf07a20f044cc85410abe14249028f8702ca1b521e0c33d08ea050219ec1df028109c60a081df136e05042af8475134226241ee8335138d077e1e583cf0abe10ca0a0c0f50632050438681df13aa09c419e80ea86db1bd4277433d879a0f4419e428b87960f3c06191c084e31c1c18c83cb079e09c443384832382070c219809d113a14dc0bd838d129509c60d182d11245077e0a08365004a006c01085b90aae09c44dd828b0906068c13b80e703be0f7c0ca8ff50a210cf68d78b5485170f3c1e584330ac610d401080130656032c26d877c84e3155c13883c1112a14f44cc8365038f076418c80210b720f341e881a3038e09dc37a8b5507bd09c61b280210b720f2c1e683cf07a214e413885630872032413a828b215e2d52145c31901d604a47798ebd050a3f020efc56306320f341e88d490cb21bbc5aa81de84e314e407a87070aae1ac42b583af063209c41f088910346220c30f87ef0fbe11842be4271834614e40ec831901ea16643f090492636208c2ab891101ea1c1c1d7831904e2134c30f833d200509c618c8707075e19fc801861f1279) (ReplayFast.packedGroup 6 0x27ba00fc349065d00660a982b50032007c07380cf01a6049c095857108be07040f6801903ce16b42da801107da416c6848fef03463822095c4650255049e0698127019d04ae23789a2824f119449d40d39096034c43a866919ea21c2069c0cf10b2034c230886881a7431c067c0cf01a60ba4093887502a6212c3348871232a0b5c41f4127841e210a069c15305b2033e30981dd01a6033c0a981c10736301416a88be819f034c0c08153019e0b4447d40cf8c36054c06981dd019e0b4443e40cf82a6033c16888eb03be23e2067c1db0ad2054c06781c1070a0ecc0be853d025623ac477882f073e187c48588e3210a1c0c8c086ab25061f7c28e936b0bd61fbc337812682570b440a940d383ba186c0c081c1070a054c1d9883b10b220b4434885503b215bc069861f03be21940be853d0556210c1cf88751096421438191810d564a0c3ef851d26d6182430187ef024f198c23e840d0256049c2ec874c85570e6c0e041dd8c36184c0c081530c520b5415581dd180a2332155cc0510f107760a9862905aa0aac13c8613041e07743008c0511b507760ee895f10664322314c2ab0c36060441d8869041e212c300887485570aac309461b8c2607041d382ab8e36402c15546138382054c436861311420b441d389008c2706044f0886d0382054c168890107520e6c4f789510c0226320c0c153030221b430989ef05aa423c468835f13d619a44a84613830221b40a9820f05a224020c0c1850c26301499d8181116d18661fa8dec8c2707b40f3861308fe3a0a309c023002204fa306c315001117c624d816c8bd315740c490ac8bbf019c8d143578a860d5a139c0990bfa09ca2eec30d1cf9170e07180268b8302b405c849a8b7b427c22c8fca8a3b05f40ec851c8b7711ac960420d851e03b4017820d192916e6273916d0d160bea2d9c6ed0dd607547e681490936484411545ab854201422c5c5dd0b15004e00992728a53004c29445a1802645922cdc0131e7d16660098cf28b2b004c35b4191802606422c1c013188d1606009933e8aff004c3b1456180262e8a2acc0132551155e0098ce88a5b004c8bf409b8026026a28dc01319f1145e0098c5c89e7004c8aa41838026060a26cc0131fb5135e00991aa80df004c03744d3802630ba038c01300e112de009881c895b004c849414d8026053224dc0131fcd05460098150804f004c013448f8026170a245d2d3258d120e362860c85871934161447d83da079c0f4831f25590b361668434879b07641e6446783b22082222c67f0c35050627c814086df062c1b74433807a1ec20fdc03503f5104e2e68d3e87c30d5499a43df828e4d4a094c08d02510f5e1eb8d3687a3004c15a815321b10f3e0ec90c4879b1c0c5eb43cb8e061d121e0c27916f10eee1528ba086fb177c31442cd8876157420e41f181b63fea0e0d065059a07c40e082e922560b348a481f102a62344167890085d30b4c0a942cda2564c2c155d0b302a50aa60f681e915cd07064858589120e19a44714153838207a40f5926b02a5078e85b88bc8393052c3b6418183ce07a415d4153838206040a981c90556121a0e4c1c105d2072459981e306fa11a4155886c83930aa40e081c91666470c4ab883e83930ba415481c103da07a40f591c320b20b1437586f1039a0e0c16688d1117e0ef445b81c923420ea443c860111b50b3616681c086fb06040f481eb20b2269a174c15303820aa446682cd92ae470a155c1e903d64162154c1c103d207ac82c81c103022ccc15482ab03c621b423489a68557079c0f492f885530704599815313c20b8443441e382a607040c082a903c621a2154c15303820604239846b1345078e23388588303039431882cc82a706140e091c303d607a416281cd0de21bac8ae85bf0046007c2dd8153083a155429885910a16426a0a9c1c11666470c0f4915d03d6416416280cd0dea2e540e881cd0de21bac2df80230032054c2c8853309e2129c154818110b221b4428878110c106060e091c30dd607ac0f482c502a6164c00c915d0de2073492f859109e214cc06686f5172a07b41c18613030215b40f181d7055625944cb897b133e0ec4342814302f6150435884d920fd0aae2df8023094e45a44b689690a824ce20f1c88f22d2221a0e4c2df014d06060e091c303d245740f582c50b5a00440a986f1039a3fbc00c81d10b7e008c29984a7055226c421c889703ae07040f481eb20b2272c41a81ed058a07348e186f10706260c8ae899b1666007c008809d019609e4330906d13a1054e0e08b33238607a48ae81eb20b20b1406686f5172a07b40e686f10706074437586130b7e008c00c81e7003e004429b815309e2161c8768555094e0aa41be83c105d20274065827905560e140c089b113a2260c41a88970796272a0c0c1c1238607a40f59059058a1bd45ca81ed039a1bc41c186130302261c1dd888a830309e42b781c1238607a40f59059058a033437a8b950c260ebc0c088ab13de25dc4ee81d702f6072434281430d6218e483f4181875e15bc0e091c30dea2e540f581e9058a033430990590d5a078c4da89bd112625a40c0870103ae44920f1c1c123861bd45ca81e903d641640f188371136275c1e5c1d70cc1078e40881e303021f4c443874723750f0643a885110aa219442e81e310c10df64d68965132e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81406c80b90596206c388839f0c3e1a3c00b81270329206e102827919ea136c06c82cb1fca321c146808d01720eb440d8822906320c4400cde925a2356a05cc2b502a606b405c8800906309e414b8bb31b4246223e8c2010406002c3e8480d885a03f440c47e789ba33923e2c50519211a3e3098228834740ec0d14205980a08122d0c00b0f890dae1b5868f091d0a3e7eb835f051e18646f4435f9d4e0fd4755429394e2292c3348a6e840b09e410282930fce16841af919504aa136c10c82c91e5609e426d82c901ba0ad40a9806e84ff1fac13f8bb28fcf010c12382c702fe3fb22d0c293040a09e4571835f04aa4654847827902ee0a3426d82c9039a07441df86e90dce1c441d6838320763f2c5aa8170852b49fc8844293840a0a3413c8293073a0a5402182470b410a5613c828d040a0a4c1ce880d2072465483387e685270814146827900a20d74847883722ba095402182951fda168406c80e10b4a0e7c1b89195175e0fb42438a6310724a7c72c8317052620c241cc1650dd920de102835d048e423c41b8cf506cd20de13c8205057a0a34026900b104620d638883ac9067461c7e1432d8b2a0cb2418c83110660a5c7c492191e4520ce6f492191ba920c66d782971ccd168615a81531fda169c0bf85a104e920364069080852b010c12382951fd920be08d909a905b36ac25c8dac8d9f1b3c2ec481da2f61ce228fc51f08690d7e122835f09b60b1a35bc4cf099a3e0a2d9c58b07d90bae7248d6707ee393a10dce33097a3d02102c2b502a60a3413c82eb06ba093c12b908f0436086440e85b3211e207c7ec82b502a60a3413c900b00fa1c4441183ad212a1adc10286d890470ad40a9826b06ea208624d81d48b6700fc95085b32015207e2438a63204514ce0c88532903b039415e848714c60c9a40dc04b103328e41488bb290230d7412b480d8b4e346a141c17714c6121c14147e785261f9c53782df18f51f9e3f382df10072a4c60c47e7a4ae292a149c65705262a1c16f8ca2852719b432b8c3505be2952146c293051a09e489590770fcd0a560bf82ca85270a3413c912b20ee0a541498dfe9003126c35747f39e521a647b2441188223d3a3f8c15114f91fae7748eeb07ee360a3f3cf6b052e378a0adc15b03a9070e0e18f5087972cd45858a9916ba0f2c5b247e5a4ce06e23e9c6b91fd91f462d28228829b07540a6863e8f9f062c0ea47c98c86298a3e2c0170b011a7e37786e70d3d1f0675a8ea7080235d23dcc3171c190ee602f8fcb07711ede18f8e2e8f6b08f46c8428d851a1ed414a8ec48f6b0a3474e472184f22b942db85af011a09bc504825106a608ac00580170c221dcc39042498492449a0efc09103bd1ece0ae81d4851b0a441468f6a8f630ccc8f847a582be07523d1c57f03a91e7e08a80268f33016496b47838b6e0be23c0c7830f0114c60c8853084770c4c11d91bc8dcb1b945464789832a07520f9d1e103e51e0e5148465173d1e069888a2c88c30b3c5e6846117a51df62e7803924711dde8f792068edf40c4241476d8c76120a3b1c035244115c614e85708ea717ac3a945a1803a16823a7c097012618a23a6c71b22351d2e58a846116391d2618f8e368bf317e420e47478d6606522b8c0850ae11d1614d8741853237ea372caff162a2c8c3728b1c8247040c926812309ad1cd60c787278316009a37dca1108ca11bc59f46f98056475a376cf8d1f591b963db90848dc31a5c32b46dd80ee060c0ea80d501ee01bc0dd46db8292075236ac35304a91b2e06f80d5090d0e061c091508d7b1c1c0ed807325911ade0a585611fea05ac03e857e8d5f03640ea45dd9b9e177470346ab8d5611b42318a170f822cfa355cb5d143211843e08b408d530dc482046a18bb203bc92f465b8e1e157c2c8406580ca01840ea464b8242196c3b941dd8c96077234acff909491a4e31881a703a91a2604a81d48d0f061c1ce81b88d0b05241ca80d92212075404a811d09e5177e2e581f481df03bc2ef458b81de162a0efc0ef03bd19f60779348885303bc214467381de1a4a009c0ef002519be0778d088cd703bc90f466381de320a330c0ef1909197e07791368ac303bc2b0465581de2eda329c0ef0ca5192607786948c7f03bc710463981de308a318c0ef245118a607790128c3f03bc803461b81de454a08dc0ef0235134e07784d280b703bc02d461381de428a25fc0ef097d182607790148c0703bc324411181de04422ecc0ef0df5075607781d48b7303bc2ef83ec8aeb11cc59f401b80361d422b8d029006a477227cc4f918d513de28084f7183d147660b84fb182512ee15190768953045491e40cf819e152429d8abc892b0a4411e883c88fb12a420e440d82c60942197c53b15290ca633a859f1fed0ba650289ff0a762802168c57520210aae06180fe841f13f463341e38d0a4b920efc0952649077608684bb0929068e2dc814f09d1033e55f8543184d0066067815300320b5442540cf819e054c0d182d9003230144a841a38032212a0c0ccf50011033e45b80198032033c3128caf0e36033a095cdb506163742093c6b30651034e0f681e903c5033e06781270256034c41f412b824e07b40f381e90dca0942093c0cf2462079c0f49105107d034e0f681e703d21b9415d40cf99ea07040a982d905a227ac48083a90cd2) (ReplayFast.packedGroup 6 0xa1e1448e768503306c1408287053239e2245cdf31d6e0a647ae44679b7e1d146f044619b7a0a6c6ef43cb883a149421d4383812e064420e437d9f663e641fd8da6843f087c2ac43798936009c088816e86e73d9c3a08ec082832c645888aff163a050458a43278fba0022179c3150f710bc604a929085a7155481942d186e20be42db8d1a851b133c168427d812a09d210fc04702e5073e382869a82ff1c1c37f8c9e829b1c942a4853b15b502e61468279029a073c13e803f01724a8431c40b984fa053407e82f1029a09f407e81cf005203dc13c80b91b9633d426d845b02fe03a410f82f302d2057432a81d509e6062c8ea83271cea1aac16983f91bb90bce0a6827d039e372c0bf80ad01ee09e401f828d0d020eb405884f309361f3a056c0f7007e060c056882085e3492c84742d3839e02e4230874a859f2dc414bc71b04ff33d426d864084fb462410fc14d039e09e483c41cf980a33d40a680b900fe122c8058711039e19a410f427b9d6a4a54755420597d219a45f5417f82a60b4c16788d0829b05341028019051a09e413e827b0e2614a4320817f0c4a01448408fed00160fb414b427d829a09ec38986411ae202e413c9303231109ee13c814d09b629d2137d01922ad096e20d8ffa840b44cc0a641cfa54a0b7c1698a42829b02e41468279039e28240a6839d040a09ec1f08395228e16a4379414d8172073c5048c9b0299087e970928c843b43bc806414d8172073c5048019029a0a3413c83ad040a0d4c13d825500a208741a9908f07c2402c1ca804d022a1ba41b9802704b61b6c365843a840b02e40e78a09029a09e4102825704aa01448f88296840b073c05c835d1411073e0a680b9051a09e4083928524ce11e4102839d0cc6073c1378fd8839f02e40a6928504f20a34102839d0cc6041c23c81cf04f61b540288fcb04f9073e13c919509b602e40a69285051a08141ce866320ce041c23c80ff039e014413e91f115ae09542d285af0b6217841da91470bb217a435f4205829a041c23c9267040a087c13f826f829a09e4137427f829a462210fc14d01fe4a14146827906a609ec13f804d07c108160a6810708f2499c13c821f040a09be6d082030b4a16e414b42059936053410f80ff01ae499c05c828d04f20eb41ae83bf04aa1b9c11582050b4a16c43e98382843f053407f80d7250a02e41468279039e088c15d821f073e198c7ec421f8b4233d431792b6839f03fc933827904a208147ec414d84de0a340a681b307c1053613c826f051a02e40a68a0904f60124950835304aa18442f981cf0d020eb20e7c3bf0dce19541798382829b09bc05c828d04f202c406080bd039e079c83b852d06a64b3c36a821f04fe1c4410e814d0e4e0eb20e7c0c104f209bc82184db013a02e4146827b05e203e423c842f084612044068fcb0efe0aec296837903aa1c441cf81cf07290bc613780bd01820a3413c92ab020a0d5413fc3bf0dd21c4498c833f075a0bc426b427b86a6095a137c279051a09bc05c8a0904fe491c128825700964a841be872123e210b4218842721ba1264193426f81720a3413f9247102209e467a84db013a02c4060842d0862109c5c390dd03e20dd415d83790e220e7c1df826f068a0c9c13d8c6316522d745a0920d15310de62d0828d070a09e41d691190c5e2d7454c8b630f8a2d6213dc3271ade18ec13d8ef8851f03bc1f7427f851e02e4146827920ee42042d38ae506ba09548f8827e86330d7412a428f81720a3c4088a0885230074073428f851e0a341cf8811017209e4058831904de0aec2d082910ac239d467a8711077e0a341cf827909b619f49a8437580ca088a147c811013a02e4146838504f202c406080bd06320aec40c84a101f2120423c877f0fe20a3c0ba837504de0f2c14882d30ac22a2c5848467161d0dd63bf87f101720a341bc819306ea0a442b08e7519ea1684146838504f2136c2c086490dfa2f04317c2d3262e2c322d0caff05a62c7a2c0c4e30bb219bc1da816a8ac3100c90b44a1903202e413c87c125ba09ec2d78ae525750c6640880b9213e206214bcbb3052e2002148c63d052235a214ac6cd0d9d0a3e07c81d485074a042504205a61a16bc31f40b9840a02e42b082830c4e41648838129191e020401f8fd8850708142b08029017209e414a8cf509b604a416380810632323c01f828f11920a0a14ad10924d60a5426d862f20862cc213ec7eb04fa20022b0c0b9040a09e42c082c709b6410c2b08d708b0302e40bb820504f23f2c6b88da104fd158610182010b4a05fc0058229058d0f0603082288173081415a815304f202e40148cf509b629d41e082dd06aa0e543429095211e0efc3749099057a1b6c36c8095023a160401f8043103d0f0605c827919ea136c09482050782020401f804323110f0613c8cf509b602e4102828d01b201ec41182cb20f2429c2d78d1b231104a600a85a081730ad40a9828d04f233d426d80b905ba0d541f0814922de0efc2b08834817302e413c820523123684418820104063f9400585a522ba0fb205cc27919ea136c53a8205056a054c146808d017239ac62683c1025218441dd849b0be20e742db816b05f24d42094c0b9040a09e467a84db051a02346268e6b0252002c02588191fca457416585b3076a3caa05cc28d0252023413c8cf509b6)) (q (ReplayFast.packedGroup 6 0x293a44fca910ce22a7244ec19b033e38f21a7c34f09b5226e1e882c4857f0afc26c488b911638dc1868f069133226418e830d1e11226671483071c75225e3348a80852340b43188291027d20b66b180ed105922568ab900d23e1224e128835923e1224622b845501c64bfa447c4dd094922360bb8fcb095a4cb4162488b860e0c7471241b9839a06e242cc2c7095a0b1437a86f107a204548be470389ae03fa1ffc85907fe3dec2018d9c87270e4c3814889a13e088c98f806108b91c0e1c58a8e8bcf11bc2368a1882ff05fc38187091945170e06f85c289f31bac2f344f5841e13e428184f519150ffe20283ff1b31221e0d581d4910b3dec25c8fa8910706646fe488185ee19f417c8119089e4bba43fc653214121f62648f4e89b7136c5a4436b829613ac374836a90f72b8429f8ad88e8f2e3c5a646b5863a38521b5c6ef0dea0daa107c4f9041d0e061c091de8bbb177418d831d1c19184e11286130d6a089411183750c26005400b874690f33e0472f84b91c9116562ca853490ef29946328008905b20b42678de690eb152c54b48738112056a438c0ed2009197e0a5865e90df03bc0ea8091004d1a26048868890cb003c93b434790ca0d1c004834b16ed031606280b509351d0e32a874290db37e46ad84031bd1219e4fe8a690a8629c207acf3101ea363a431cb2316262c7445a88b910ba2a32430c4cf1ac9217e01b921490b700dc2f69214865f152419744b389663cba427c31f1abd210e1818e7e90830c541818d6a90673bf41858e8e8edf2c745918a8d0f162c4a28ec5cb0ede07da27bc00909ee147210fd08f043d1dee82d842b1a6118ce309822686833f2c1a045c1909e3bfa1a8c04f0c61087e319817102e643d410f85c101fd087e319865902e6496c87a907d1fea217c00c821f036606d467a8b51169e0d442a2c86315f50d46419886d169a15145b3421f82e6496c87a907d1fea217c2c48b51043e2ba44218840843f39d410f83508c6733d40b983b724b60e148dc90f510be049481f9047077e1c4431980ff10ce041404e845f0ef62bdc54481a5834a2bf23bdcb511ce918ce05c8af715f62be45758af3140e13ec73787e30ef6218457e839f15d22bb41a4863285bf0b7c50d483390b620ca10fc08d043d21b67e08ebd053a37da434c14b22da4d2c11445c1836607042e0486783d643d40b980ff02e2011c046849a90cb2bec575834915d1218e57e88618dc22bc242fc17324b627da1a3c34d068e2e4a28ec51d0011217630e86d886833fe41f48a7d0bc20d0242dcebf053a37e242ccfad1b4610047c24857a39a10d242ad11922a10d5e303870106ad214618d8f24909f0c2c748484b8a8629e2423d15709cf40347f284e709d2178c95f4843862a0c4474d47b78f6e3a32420ce9306363c9a17ec11905f91266145854509311d2626186be88cf3b9c7b543739eca0ffc7a7435186e60d4423345dd8e923a62245c5a5214d0d4614f835088c3122c230829d053e3a62140cdb105010bfe30b920884230bfc2ee410f821e00d410841b18362075241fc1910a6920f605c883c835b06b40ea483d82a622bc16b890086bf0d7c75f483b979e0b5c60c483987ea20de1178ed0906b1f4c7a243099c6a3a541848f02906302e4994482387520aca410c71324d50dee55382fd06f60aba08cc11d023207523c4c39b0f11207e15083b687470ab415983a323f11c868d691110e4109ce139839b23f1206e5058b1f08e62c7240cc5a721ed20369378c1887e70fcc72747e98fd21fc658f8a0b05b22bfa3f4c7e905aa0b845ea47e994a20b5c51a47dd8c8e0bf23e9cf3107ea3cca3e7ce9d045e3b32203c40722f51f1684d90ce8f73133c90d47b582ee42543c746918d22449a3a5cf85099e398a355c45f0d550b4e169843a8e8b2ed459c45bb8e4a16ea3a0c74105ae0b845214741950a0b545fa472795362d7c5b3878b166d1c9639282d705c22902392cbf305aa2a0a2ddd22b16c515d6961910b258616ec2ba4721899a3e1a389c05d238e036441346ff9c7613347b146ed8fd23fc48f3414d8af205322c1c1c10b051ade26386b685a30a9416846bd88de1af22cdc5a70b35124601b8490895b1b542564649809a1922371c2a3175d05fe382817e8db3076483846d596660062367c3710b520a842d38d7704e91b3638286e28947047c25146bf8d7e131c8cc46bf9f061334722469b979e0b54525468f801e18e2179c2f31c610f2e1e584348d0b1ed474e46739792368a337c2ad0c8e09da324cc690de5191e15683710565083e1078c768c83070426b463da0ba35e224fc2f7093e0be2317cbf117da2fba27fc15109d513e627f850509f1008e2df81ed0046079c84d90cf21a624fa313ce1b0559184608d867284bf0adc12f45f381f607521b5c36b0bb116de02e8b8700c9029e38d80a6879b0e3c1e645a1a03e0bda2c0c627263d089e0328226814f02e405386468a5314a427f8503177d158608d84a68317062c279453b8db6025c2794539a13e2562296c613044914a65d68505175114960e081bd037e01042bf44dba32e2a42091d2a30245086e266821a869f151c2a28a9c850f1bb4143834f1f090a1e99183f91ee10a16143829b050e0a1477244a1808e18c224cc53915b9019e033814b07e10a6679e8d8f08023cc2144d25b02d5) (ReplayFast.packedGroup 6 0x1b1c18e8ac4820316942d785b1040e1ae41bf40258a56147c8ed8169019a030c083845f004a05840d286af2266047c0b3827901d20a841da835511ca0e6c4408101025b04b432b88f28203144427883db09ba21e4080883b162d0406080874711f605fc0ec928f221d040644f8ad1158e2acc0808ad28a57353c066451f82d20334061810708be03fc06a80250a2249d40b081a50d5e047c0b3834505660ab42fd8d4f076a18cc15d8355091a0e6c24f85f721a6176433b88fc867f15c47ce42ff8d8e0b8e2f680bc834b07340b482ab0199047e8ca811f01b6036406b80d503a2033403f835d02d600942888257009a1e7c7f5901904aa08ac7e585e316a904b61758801006614aa08fcb6d019b33d40668169211e44cc066807f025a05940af81690a220aa448680b90d020efc37590c305c60bfc08f80f7034a44146d087210a3e21e20d2c1a515f5047e0668169077e1ba4096815f02061e9432a811e85ff079c88288ae823f01fc279811f005213ba171c90f175211b45d542a980fe01ec0f482a901b2135c52991c7236e0cfa154c07f03d201dc28d82a904523f942d885e3047213ba154c07f03d2406408281190a7616f2144cfef1fb2169c986412d819a01fc83c812c8473146c2b0412d99ea033407d80fd0ee211e4066807f017214440af8169025a441457d8af10d0206963338afc825b17cc07d81e91f96062c28d827d020b317c80c40cd99ea04b417180cd05fe4aac14440cd85c604b4066809d2266423c34083bf076e1ba4373838505fe04148228b8701ae036c7958125008e0aa41ba823901722a2457b872f03490bfe17180cd01f2423c250836685c704b4066907705c62e1c822812d06aa0dd405c82bb1ded0b8e24080b9019a0d540b38345085a10bc23c872117522e745528bad241a2e2a096c35d04aa095c8ed812d0a16455c8528481025b0d7412a80cd04ae01242888367029619540969045170e16dc3cf8911041104b6066835d04ae01241b380f90c61033667a8107090204b4489928501fe0a244fb816b01b60364066930d0b5e169c56b91cd0172238a066c12d020e244c94280ff01ae035414489f702d6036c06688e7020e117c89980e91fb2498c1718af715de2bc45448af907b6151c0ec870905fd239e215804f1fb2234c3cf8af715e22a242a388e691f302e43b4412d82ce244c48a80510406169407f80db01b2041c22f8ad706aa02e40d688f9121e04b4175490f95e2243c5d449158172244c3b4c0ff01b2041c22f835511ca06b415d87689227041c24080ff01b2035c06a928524ce14441ae816b102201348a382550f3e24462d290190c7d122632b926917110e367708f8887132c5c5a28b2f169a2d245488489168d0e1e1c6838707122a22487cb6b171604045d6490d9ff2373428848e392022ba20d6c00911c62ba2056c0f7035a0704056490b80fe05a41b749099b4e08dc76e40bd8b8e484a058c0b1017a126a1b7c029050d0cfe19d833f0bc643ea154c0d50552426426b922306de0eb2171ca3910020b8c3f549059e623d0c4828e34920f38d41868f02920b0434146490181ea0c5451c48fd80122d3c94c8a8c91f718bc16b92f691f32a7c5448aa9155a040455148f783ce1c0a47ac25103d21c0a479c7eb10020bac5d9803323f61cb439987650f36296c1e18ece8a572ecc2e38bb31002452c3f5447d823e025c295847c91e33f5c476c3471e8923ae47588ec91df171c76248eba50e0ff447548ed91d23afa475ceab06163c5a474c30b1e3d239e761830b1e412396933903906e9238e5b48b7702022e0a3c1c6470f0619ba470c29f1b81237e82f8e8891bb359c18f8d7491a702e457447139f6e398c4058ebe84fb01fc8e390a70e261abc2d7827c831f234c761418b831e062a46dc049040d068e8b681a2872328c405c915b17850e1e1c88387151d19b63368ca091b30c2c77e4875869e21d45b048d3845e3b6a27cc6e909f114fe29f89fe91a3364411b8ecc90f7233442880088e933d7c25e8e3a8af313c43a44527854230da15fc061057d05fe2bc817e817f02fc293459b8daa166a3cfc1ed0f3d1b4e00c913311a11a4e023869284bf02e412f462b8e161b4a24ccacf093221ea235c62b25be28b42358b9e8aff02e45ba8a3305b22f12130c08323b2422c13041f3806a07ca1c4c38915d906f62bf81bc919f02e4379d27b17090e365468ae9071a2c4a30dc6f31fbe052430d47b78f6e0c5418883171c0d1ede3db831b063a3812428c85106220c5474c439387262ce41c48a9c919b3eb434c8f3c90a3214474848cb813605c2464c04d0c61231e08c82f6918b231418d831d1c21231671d831f1d35215642a904091133f943c788889123116484f889091833e6c7598eed18de395a45fce61097a3ed215fc2bd0445086610c82be90733f2c22c88948f5b0d7c5938839223d1a3e580868f05ed10462088f648ee7003c3b985b10f59116e2e1845a917b22f4528846f185922f6238846d149d16560c885949177099444d425b804e170c12d48b9911a47c245ac31f05d522ce3a08b0f16ca0b6450e48b18cd22872446c177111912b684180e101ca0faa17ac4ad05ea226a456cfcb038522ae6d282371db522364468fcb0b4a4b2a454c30b1b11229e92482c6914712e46cf48a19eda2a6a44bca7f112e))) (q (q (ReplayFast.packedGroup 6 0xd740b0802301fe499c06c80db0376161c1da85e90ac610ac28883550d0e239433180e90b72138c05840e981d202e409640c3874e008a058d0750d4102be1b888c680e30304011402591ee23d2011c023015e01dc06180d900f6009405882b502a60de400e807100fe18c40b7814901b22084081826d04d6346a038c2b502a601c483440c3818602c4057807f00f6008c0129079020a055c3188c5501ee03ac1b791c705124414351811f11e1041605780c300fe02c4012816f0296052407c40eb86761a4486840c3815e01fc011802506de476c1ec80c30b4e03aa058c0af020a0ad40a9815d0d5e062c06c80b102e24a4c1aa827c82e304140119068820b0d8405780b100fe41e40b18023004a041407b87b306de0f6421885a50b5216b42c7912703160bf486988d30172048e2948b26820b02bc0588023020601fc83c807b004600941b783d905121694893905b0a522c9c77b40b1804602bc05891db01860f642d3906901d7040c06a848c8163008c057807f004a0dba057c0af0046009405840af815e0d74011810720ee00941b0905b0209034e2e58dbb240d02c69558170815f3034011c0b101f601ec011802501d602c48b98023004a02bc87c916a815f02c407d807b00460094057814901a502be01180b1015e009403f80f98d4602e459588ec815f02c407d807b004a008c05780eb8296034e318816e815f02bc13c80b101f601fc03d8023004a18c40b7814901a63fbc24085a50b524afc41786a3220a023c38940d3804602c407d80af1b6e01ec318802502de05240a2807f00f60f7c351908f077e0e6c37582f709b2471c88290d3011e1d2c58b40af816203ec01281e7015e052c8b58c290d1608e2057c0b101f6008c03f90f70b5220bc1db80b100fe009407d807b0c62476c867802307be079c1bc801d02de052487b85a905f6072c35180fd22660a84330809b211e0efc1cd80af08421b9c29840b180460094075821f02e2034c12680b081d7030c069c023004a4c72011c02323b6009406980fb02c605741ec81d508f212042d485ad205608e40c580b905fa30a41b0871321a613da069c02301a610b4075804f01f203fc21691db01b20a2207cc02306ba476c069842d09020d843b440d38046476c01282ab01aa03646bd80f90349008e069815d0be6058c07d802306ba117c012835506c241e409181c120d60ef40c586eb118e09f405c90d3218606b2091c36106aa05740b183b5160202e48999079005206dc41e851b0316184413e8c290f5a2cac5658ae8823f2bec2818af08233100c6ba4105817214a43398ef681a7034c07c84a1004a0d7401180d302da44cc41e80b081a7008c1ae8481004a4a140b6925b06c223e2011c02301fa2f6c07d815d03aa058c13c802501a60ab404a84f30232046c1b090cf21a61c4c240832681a7008c89980fd17b603ec0ae81d50316146c0b1835d004a43dc2d285a904720bf4867835506c22cc40698481015d034e41090c3017745e492440af805230a41078389253620ea011c02501a603e405780bb094217c48d9802281a7120407f80eb205a034c81c835d004a035406d82ad056617ec1aa8361076a23942d982bb011e4242069c35d01d6415c46485a501b62b5c2408025009a04fc08b8c2906c2034a075c0252625035e2578d9281a713d484840cd8b9623ba012c0d7019a030c8348cf501a6033406180d7254649342bb8025211e047c06680c301ae040c06a810702ca01ec95180250a220aa47fc910503ce476c1d2817f093a048c1db839b093d034e06680c301ae4a8c926857719ea047c06980eb0da6118c46140eb81d6034c06680c301ae040c06a8025023e0e94082908f01864a8c083913301d21444355817f0dea082a082c0cd0186035c083811f005103ae06680c301ae040c06a8105020d034e08f80cd0186035c08180d5020e0094014810501d607a40f680d31e364a7c1918ed481d7033406b80c3020e040c01280d5020a423c06b80cd074a047c0618107020600a406a851102fe1274075417f960610d41d18819083904168ed817f07b1035e67a80cd023e0094061847909021444113814b01ae0b6c486834120320bb40f481050242205427989f706ce013438142db819a047c01280c308f21204288822701ae052c16d807700f603ec8e3910503ce476c6a790f70be6146c2d38565070610e216dc11f004a14440a589f701fe0d9c0268feb20ae16941df8ad705b5089e0a5903901b21b5428d83b9020a208413284f3023613bc37486ef0dea12fc86140d7890214440a58025023e035c07d8227064214e4069851b0209089e06b80fb090214440a580cd0186009408f822717b6353c28d8564844f471c2408d4f076e17cc580834e81af120428880cd0186047c012926701fe0d9c06a80d706fe243480c82270f3e16bc026866e86ff03340618481004a0d9c933851108f2047c22f80e906fe10ac2108d4f077e0edc2b286e70a6a045c26e9241100228e45d989010ae21b921bfc11f019a030c07f80d704461204012851108f2353c1db839b093e0d3e5a7834f14ca2c447a38edb06463c820d2d1cd02ff169c246402586c20092080c3eb07d2002c2fa402582c20694357811f02ce05a406680c324ea03fc06a851f23b614ac0128355077a1b9c08085b9038620041758bb30332) (ReplayFast.packedGroup 6 0x3fc2eb85a902da081486787c5025a4c3a102c2930d360b54102416d86d245241cd91b900ce29d438d90e702ba33d460286430c4a160407e874d02c6050407f85d70b520be419587bd04f211fc31a8b512536218a0a0d1331cd6195406c842f03aa34c458084f521a62c9c0a040678c8611fc03380fd19ea144207fc39b0c4d019e602836914ea1604033907b0576189407f8d7b01fa190c38d90e7229206dc1cd85a108fe434c0a0406794ea188c31280ff02da019c07e8369180a160438d90e719ea452431a80b907020aec735852721220bac263838881ff03f41b48c0514ea189438d90e719ea45248dc913302b203fc92d804d0f7a0a421c4c86d17661fac2f6885f0c7a08dc6cc4381a12244b45a840ff94ea160431286430e36439c15d827f0736386c156847f085a339473940fd8e3603f48d0827e81fb452407e839b052d03f653a814b0e36439c70d877906d2189431191b12372127c8b183e509e2059c07f80fd0702301467a91490c6a0eb413c90d31cd641ec532880117661fac17580330b8e409404187f50ff61d94398924305aa029207ec64308be0da46028a750b02189438d90e723720d1467a9149226618d400480fd075a09e41e0886307720f7c5fd848517a50e066a7827e81ff46e40b384f10c86117c1b48c0514ea160431286230e360d1467a9149239e16e43f38015002e065407f8127001244cc31a83ad04f20f0443182bb07be41ec43c8c1681ff190c53a8625239e005400b86230b7206541f48c0519ea45241f680ff1cd64aca07fc3ad04f229d4310871b21ce44cc31a848d20f603fc43c829300e60e041c483a51acd03fe07f882d0e8d0fb638d812687d329d489980190a2d0f968b591b3205a473a1efc6bd088a141482a83c517fe2fe455c89330c390f064fd8a451492483452743b980e6218a1d2c30d099e360442d8d8c8713355c1868d58870336241868d6086ff013c7f543199c2612d42668e0e83e313ac27485e107d9029e31684550bca07c422c837f014e0c641ae824e863316942a98319014d0dfe31681f108b20dfc3218cf50b760e241de83a907010e262dd871107030e044594383916616ec1c0c6690fd10dfe1ae862d1ff607c422a85e506fe07442d2824f02de058442b437fa25218b422a83e5232a1442053c0a716e10dbe26388be869f2b542858a62800f00cc1988199000e04c21a1c29d108903de0118a1e81a7021490387530bd60a7407b854301a50d0615a8894867f0114040433b82520202196c4210f1d0bf6345832c829b053456f41cb8a92212a0b0c16102ce072c0b0833b034e0bf483b801904aa0194439806e839705940b0c33b05fa41dc00c81cb016a05820e5c33b016a0bf40d381cb00a2006403780ef21210cee17e80470675072e17e804703960cee432813e839702d40d384f105fa41dc02381cb06ba09f217ec2ab05df0a9c89542eda58a31d2155c2d106aa0b440ac869320ae169415182a70782229c15382ab0fd241942c482db916619a42dd42d1854e0eda155c2a722910aa65bd8a2116ee2e146e48b7e85130b04156427d8046006426985588123008c87a809101b109b60b490a484d70c2c6c3424d8322129a124cb7d0cce2e22054d0290eb21cc43a8879d006a17ac0428415224602a42898722847f0a1c93283fe847307440b74227a36a13d2010c5b10b5e196c0108590843f0c5c14641f98b9e00bc18a823f03f1084e0119320841f0a94164420b80ba00fc04041ed80ba02020e5c0230276219204bc0970f4906ee0d981590e8506b68208342834b1ab41c79114831711d439c41838fae0f520bfc5c302b503de01a91ed01ed05c634c8e9482c301e403741538b52169461f412d803a036208fc11f025a2aac386827e825b04b464d811e825b008c75041238f260f5208fcaaf19ea2ab43348aa0820b041438490de820b2d743828b5e80ef176c03b410390ea136a07fd13301fe03f450e40ff8d8244cc67a8a0b1162286a07eca751a9e06da07dc015001a0206011808081f306cc023808d054a008c06540f7806a07da074c6950701039e18682ee81b7003c00b808081b3016407340d588060fd46cd407f80fe35d2061c6e90cb9030621886d6817f37c475a833f1f6502c67cb83fb1b4902b616888b880ff0ff4755407b89c220ba03bc2b700ae084a038c1270bf21b42012c06f02dd008e01180c1004a01ec03b8023016201c40b281570276030c29286dd035216d42d685770b720f641434071804a01fc0569079004602c403892a302de196467a908f0a2202e415491050a8902c6012802301f601c403f9133015a20f40c187a50db63fd407c40ad80464d7c038c025004605740568023004a05a40388c5702c601fc03d8103249a035406c81bb01620f648ed85a50b4e158c12480bf05120d840918544817f02fc7ff40b1804a242c038c02502ba01fc011913301fa17cc0c18bdb1079009601180c1020e01c401180b1027a04ec01291cd0b5a1c0a012c023016204ec09e802501fe1c0c06d85b515ad009601280e9004602c409d813d0e0607a40f381ed057623ac45b4025804602c409d813d004903ae281800881d3008c058813b027a059c61980ff09ae00940f481e70efe441448088b6818706d43208886816333d49898023016242a41b38587037502c601187e50186)) (q (ReplayFast.packedGroup 6 0xb46329887f1d46137c29085d8859f130c2c642bba6ae1e9c92a42ab82ca32b2154c4c9099e334a148c02b051702e4438427fa3061d9c13f409781724802049c093012d09de71e84c70e9109d61ef8e3c84830fbc2288ff4846f04347d441af807e06bc31c40df8046006409e81570f450096011801903a2016406f8024846b008c00c807d00f21e8a06ad09101aa3dc41fe8d98846308d40338023046228ea11ad129160a019c0118a3b05c22f9a118cbe704622f941ae8023147611bc1db80b916d6353c1cd935f179e2fac5ee8601156508c61708b04845f39741b788bf096a396a10acf3d1d6a08c476a42038932463c1458c730a9231b20efc54903b242148258dc280e301c484741ab86020c4c7154071a0d60ea40db81df20d60ea487684750abe1c740d585d506ba39ac03882008357157c38e81df20d60ea432d90ed08ea303c89a820302ce06aa101cfed041201c6006807083bf41ac1d4865b21da11d489a855f181e01440b38d0b03570ea41cf84f10e3a142c1aa867d0172434c154419983a24a720c9c68904ed063e2f38a1708e22d720bfc4190f1d04d609d813d035605fa00ec00d003904763448378803b007445d40e782e601f41bc40bba5e2359a052c4250b1d001e0228212800b008c31c400180ce001c1168001000a029488f90790086008c67a8d4f01ce036c19d80bb1135039e11687e90e4a19a43a040a5800202941ec40bd804602f2052c22d0002001438a8b9b02c6001c07384c7008a05a401480b900460294736880b0f2200e418f8ed70eb21cf409a810b1d92068c820923b032618e2052c11d085a08b400080050e2a2e6c01480a507f24be208ec22f0002001438a822d004637140c7811d055a06dc16382ce823b0014000822d02c6001c07387151b8a00cc2d485a71736131c01181df023a066413a80db0fb9063e0028001045a058c00380e7006600a438a80a500ae08bc0f0913b0b8a2e6c26383c521a63a240858291026a1b1439b818f0e3e02142128eae83330d941b888de823b000400281df1b8a058c00380e701721f3c159819904ea439408f40e7845a392483d8e2c800f0004002816902c60f4c00384c30e95001e1168001000a05a40b18029000e393c1fa8e62800f08b4000800502d202e400380e717363f0c73584bb1eca0bfc77a40e78002001c01f83d3045a00140b4802900460fd404080a500b239ac25d8411058a0c7405ec0670fd1001e000822d0052001c5cd83f50149001e1168001000a010c01d83d3017a05a401480b900460f543c9879b0eca1cfc39980e7000e0f348bc811d07ea3b647e18a5b1de904767688f9914b63baa073c6191bf102f62e285d724c5029641b8eaa800b08b4882907b000a00048828043045a00a487b90790b52020402c80a51e6220d40b287a51c6a04743dc8f02814b08b40008029046a3b3c76883f51bca05943d28e17023a1ee47644005a20a08b400082d120f100060008241017a0aac15d80e71b4e23446bf83c30f2a1fdc3cb87ff0f361ccc3c9875d006e02e4116832905c61cec7fb83071ace0b8416b859d1b16415c05285a9000a3f7c190821481cf0aec0008d7f048202f4155822d12120f0c3c987650eea296c6c182a124b6080c10085a70d9e003491783a4800308dc15d82ab017a090407680011c2e02e407388d11dba0b8e18e86c70771039e01b8edd07861e4c3cd87750e6647ec9108ec71da60a8484a836506e2039c7644001806e02e4116925b1dba0f0c3cd87950e661fdc8fd800124423b1c76982a111a21cec0cf863b1156108476a424185560b8c1208237257a133c70b84c302ce3b62171c2ab1afe08d495e82e3099e359a171c4c302ce368a05ec0bd05570aec11682ab046e41ec76742ab857608b483d8d98817b0aec11680bd05c623441558d5b09b6359a171c2bb045a39ac6ad42ab817a02e415d822d1ab6242425d86c705c6360a05ec0b9057608b48448237009239ac7668edd040212ec76386c70bda0aac05e8e1689c30a7c7fb44db8556496a0a9c24502a6081a26ccfe9145d135e03c816a85eb098c17a4293a25a04e6149845f21da11c422f8139100631ea149c45f21da008c22f81390525134e0118a62897f05c475f44a780f201f439a43c7a39a16a48e941d3878e02140e944a38046121a250c07900fa009a242c0b924e1115e18191ca87f7170c22b43ed80460582155c02305550fa60118a0a86630a7c2f580851fee453c198419d87d206740cd8de287d3220c7b4436f899a0dba1f2c0232642128c31c43298d8e171c19443df898e1bfa1dcc3b90b3e02f21e6d32108210f069668e588773171c33a90e107850ece4338a050a8229ea1d2cd6701ce362a038c07108710e260e1831d05d50e0622f8023001204e445e437b9122298a1b4c04503d90cae1ec85a523d50bf60118c8e85ab005c0078080857304242e142918216193450a40d38b96034a13fc5c9204d05062df814081ff1c3c07f4205874e1e220f5c89304ad06f60f5886e823b04741bd416d8986228a0a0c5b105f904b60bd870107660f34414863b05721e2a07fc6b3254d03f60e081bc80cf46e48a48c0500ce057407e907b14ea190c38d90e7085a03fc13f40fd8e3609fc1b4914919ea301438d90e70c8629d4312858101fa019c3a691b902c605740a091330656) (ReplayFast.packedGroup 6 0x8961128fe505ca1ed2112c22520ce184a172c889073e0b940bb8225844a0dd4341852c85cb17f417883770c3d0b8e1718315109d0b8e6b683171ab90b762528ff920750b4605c876c859f08f475541498046063a094c14919ea0edc0338023211e0b94094839b05a20dc4167412985ca052467a83b705ba0b44171812902ee0a8486942d1a0f20b4216ec2dd02930524172c067077e1c4416dccf500460b6a094c0670046423c2ba8149077e1bac09483b705ca0e6c17480810086434a174c0230d1d0b960119079090e0bca16ec0230d1e0eda0a4c149076e019c011908f07360b74167d07902ee121c05c878105e505260a482cf02dd0b8e86990f709160002168c30901720d1a167c3bf0dd2434482083bf19ea1ba4847802916a90aee196848685573e242018da68233046475340eb81d60c9a154c7570b3e4072054cf5d1d32377c23080a91ea504de01c8136853f0ba40e58a7b0a7a2a0209bc77d0eb21cf43a887bb063e2cf424b8543026d0666277844d03310a2e03281510f3e009c0ea9019022e18fc07281f0811b02348b3405382b61e9402940c5818a05ba018c031238909fe01888a484df00c43f741f982ce059412b41f78e9e10e20ddc4d908de11c45de418b8af21afc35b84c91cc1060e0f883ea824702e437c40ff84de22e2045c19700050226017823303ed00f6044808b0f4900ee0268256806303fc6628031085a0f5a018c3d701fe062c011803b006200f465d8d1d1a2e13042668d131996058466d81230ea207e40b38cfa82471e74211840f1a1d00f6018803b0046062c1eb80ff099212e415482cf1aa2330c69e816119c600f43a8879d07ee103c69082ff1a5900f60fc816719fd00c60c5803d007600c414f80230246058416885cd07ae108c1ea879b0eb607e40c18d5104fe34b20c1c5cd07aa1e5c3ec87930f3a15ac2b481830a9a34cc68186c907c6343467b82a50375048e0c5803d007600c414f802307ae15ac2b482ab0246100c1fb879d0f760b8c249842305764044699828b1aa2350c3cd879707c60cd43ad87d919ee33bc2a781970dc633ac119877c824700f401d80310b9a048a171cd210306349a168cce3030633aa155ccd30306336201ec18b07ae03fc65d8d1d0556345a01dc18b07ae03fc01d8cbb1a3a345c01e82ab8faa108c687403d807632a40c58d17098213348808d128077062c01d84c905520aac167403b85c6008c0c583d705ca354401d8cd302c2338c01e82d08077062c6a883d700760b4613f82d085cb0b9401d81831aa50b9617180231aa6060c01e8cd502c2339a171c0ff19890b462118d2c830717340c142bb8b9a0f543cb87d907ae09fc5308d3d1a5a348417f8d44853f173407f8cc91986060e0c18a608517352c6688d2b0076133c13fc567081d062e1eb80ff085e10846648cbb197a17ac20787af0f561e743ad87bf0f261fd48088cb3031609742498cb5197e04d413f418b81fe332425c84c3197e330408b818b196a490413fccb901723fda0c5c0ff02ce32dc0b281f9194d03fe07f83d6826b045c92040ff9aa604d407f80370b8e0f543cb87d914c2062c2108d4c8317171c15d8d2e81ff09fc07f841f1a5d03fe13f8d0f026a354c2b7828b1a2e1b1453087d90ff22934678829f031603fc20c8c4e853f2b2420c856f0ad2312a145c2e504ff04d46a985c70ade17ac8c187af0f3a1ccc3ad87f504fe0a2c66d829d0ec6481c170860a851704d46a9856f23061eac3ec8a6104fe345c2b7856b0516155423a8c48851715bc2b58569189631b423b84790ab631d45358c790c0e1b1c5d48d05054205dc176427f885615bc8c187ab0fb229843df84931a7a09fc8ed8ce284ff15bc8c187af0eb61ccc01a829d245a4794669819706fd04d66a9856f060204d413f82cf1a2e476c20f8ce305a234b213fc1351aa60a2c13f829f0856045c17182e58842343a171c56f0bd6460c3ce87f505a2336c92084e11a090b468c187af0eb6171c14e935c853f09fc14f84c70856332a14fc42b1a2509fe2e3856f006e133c2618cd1022e0a7c2108d2b23060b94802827f0f5e1b1c170875b1a0e10cc9208ce0853f0a7414f8ce12482341a145c42b051600dc26188051a750a2e68984af1a2104d66a985c705c60ca414581350ade10841908d0e826b0ca414585870676354c2e3856f006e201426782d106de0e942108135064233321d2cd1f199e0fdc0b28caa86df15bc21084dd089a13946948ccf110e0b9414e88c919bd0b462b5856d0ad232342ad8c80826b0ca414582e30b0e0cec0b281350b0e15b42b4836e826b0b44225844f02690dbe1b7850d0e1632321b7c56906de156c3368c3086df15ac2b48a72826b045c0118019026a04fc02681670ad615a40ad85231202309a19dc56f0ad615a42298c6085170b8c1808d531a2e0aa401b88051a7a0aac01b856f07ee348417f828b1a590ca617183011aa602741948d17055200dc4028d3d1a2e10e417f8d2102ca0fdc65643298652143432b43298b0e19c462c42e38602354c8ed83290ce210ac2b78ce320521d443ce918305c50ca66a985c70602476c2b7842b083e338c1948d2c860313246a986c50b8e346420f830086530a741724301a3b615bc1808cdd064302e417243018ade0a741728d2e85ff137422383eb08fa03ba171c41f1a59)))) (q (q (q (ReplayFast.packedGroup 6 0x92459b820516c6014c9aa8008840b041454d8249166e08a45b3827911ae235431a871b040a3272124d0cb161a008c50d82d900ce2d8a114cd4f02eb2bec033817516c5088e444915c840b44cc50d845f08d240045a1417580460b7a0a0c0c908f50416004906714c9035e5a6847f21da4c245b340538046286a023c1611c7900ee189830f1c79008606b8d94801b00841aa800c804309240268041009e011c01d935f1912423c4fb8021020e014c15982ad073609643b78299062a1f02029c18f12ba1bea010c047009a0924006803b008227dc22f82ad05660e6c821908f19124d7c12c8727172e1dba006c02106ba0032008c3150021008601d800c80232104076800f860636ca006c021008e0104026800d2372003c12482b307360bdc1568259070a32244fb908f26be0494081802319ea0e0c082915d0aea1dbc3938011114222c40bd826b06922c92010c00b008e013c020804d001a46e412482ad04b20acc1cd8385191227dc847935f024a3f9411182bf20720efc37e871701aa014c08181750022117c203857480232d3c3b783cf114100361b0800d009a011c124800b001e0044027804100460acc0ac8167028216bc2468067076a0e6c06a8fe522ba03542c583ff0042121a0a0c5d50566019c1cd82f710460ab4114838304ce4574247814107e203520a0c3b506d605043298289040909c67f289008077010401d4249803e01340208810844f02e41c841e98462292c16c8c1883931d8479c41bb862a17020d3d10300320fea071c0e308a2029c1f7415182a2009c2e183e706da11720aec48924f104e645e8fac8153117c3e4409182d20eda037c7b71179009601181e88027008c0128169002638f48ed80910dae09d4054830500de3a72054c6d7183a3da43628f6a812301140d38081015200940b4815d0122004c8ed842b084a0f943cc84e904ee04e45258c0908ca3d6a09cc8c50bba089c09c84f4834f0d7401240a9804a0d740034091804a02441b180068123004c8ed802506b601147f785a901220bec10880a9085610c47e7864301720acc5c240a9804a01147f7835b0026476c2d4809105f608440b481c90a1e09d46098271182d02461b180da80df3da418f806e804b3dac012842523b63a74218842b23b6004c3db8de31eb2314c7ad4025802638f48ed87b7004a1a7c3158f6900df1b142668c1c804b476c0228fef0b8a004c71e87b7004a109c21880c1001210b47ad806f01720922037c27901923dac048806f0ffa1d6c3c88e9c812318d423888bd17763da46a081ec80df409c2418f56804b476c00987b70012119c15991db0f6e09248ed86d7174a01c42158425015219140dd4013808a476c009816302ca1fcc351813f022a1c62009c1c10026069c05a805b00dd004e0228fef0b52476c009808100b20c82009c023008a3fbc2d491db0382058c0b28079030a055c19087f30d46009400980fd00120244215885105620a043c0432182c6059430d87f30d461c62180d18508cd037e14d88e0804b009406f42ff890e106c22e42f185fa0002176c10d043d0b9632b8a54851700041bd925883d302e40dd411d80ba0cfc12383d90b4a0714351842b008a3d142168ba702ae04741568529165611d47e591a6823b07a4344811d039a0af40488475051613d2167c4b3108905fe0bf848684d709ac076812a84d709ac6b6420f877e0edc375820e84ff30d44a78c0312a62172137c2b3003d060e2268182844b059c42840ad866602b20f6c8670766152c29f40df81be160a0e2c42d038a09e40288ba6838b107c7a4842b085a38d47a38f370d8a171c7fe87fb0e62376c0cd803323c9050e1b48000824f008c00c408983da0002032c5cb0111007e67a82e50c6a02e40328023141a007c57b8505003e02e40938aed0286008c1728635141a19a4418414399262bf2093c0b9003e050c35686b115fa2bd43888126828707140a183af05ca008c05c801f140e019457b8e6f0fbe1e1431a883108e628343828b7104de18dc30b86cd15de0c0c6918176838b050c17280230172007c503806515ee39bc3ef87850c6a20c45b881b70dbe0714112817b023e419c57e867115e1050e1b282e50c6a008c418801f01720e1c1c58142844b007c05c82e50c6a008c506867f15d61b7c33b8a0700ca2bdc7378831044a419c3348afc844b0d943ef81db070e0d5413f401f804602e417282e10c6a2834510801f0cd228ca00fc0b905ca0b840118a210c6a28340328a2d0e22324c1df8a2506aa007c5114143a0ce2bf2032c2e505da0b84835908f0e3a18d40db80b90002008c506835514461f447f28225144e118c0a18a2b0a16139c434865f234e2094751852300c9050e33f84fd02861f0c1ee82ce85db02e4038854485cb02e4172806715f10b9667a80b905ca019c5e182ed170a0e7c3348bc485db02e4033906b177a33d45e182ed172211140118a2e85db0d541db42e580ce02e4172811f20ce2f1467a8bc30cd22e12172c067004633d405c8b71141a2e6451782e5177a0bc423582ff0a0a0bb217fc0b9145e240c47f8cf5141a0d141a683bf21921c445e242f18f6a0f6c35e42e5832e0b92176c0b9145e075c48188ff19ea28345de846b0e0e16143f1880f05da0efc3888bc50cd22172176ccf5141a02e41aa833717210b9683580710759) (ReplayFast.packedGroup 6 0x5943218257020e3ebc0c980d9142612d47d4427582ce3eb4087c06b021e1a5c278804f03ae3fbc1a885a504ea30a482d84f484eb4d8c41c410f821e014c1ae84f123b6013c0a88274821f13c4258408784ae014a017c27f1ef6043c76a91db09e200bc043840d003d0a0602784a8805f09e47d991db1d6a13c401782a51be200d490387510f76075c7d484af050206248e88f1a85030b0c0c48f1a810f1a8c466824f00a500be13c8eb5055a3bbc927828102c6367402a802f0b2e021c2138f9c85033cf435188cd0c19043e08781671f59043e7bd804f02a2043a129d1db0d4623347a2860d1d61043e7bd827f021e06cc0eb91db04ea04e47e38431084e0594089852f04a62c5c58d8a8d0a823eba087cf7b04fe3c6c79e91db03ae3ad476a8df11f520c8c087427f9ef61ea492c822d02863dea13ec00d0f3d09ee2b28421107d081e1038e5881a7034c79b42778082058c0b2802300321d3c224837884eb1a8c4668139001109ce0b1868084db008c1c1426786063a1a126d27f058d090601a8776846f40b40a3416d99ea05b463d8c191a9e19a463e42158d120ab2108c35d094205aa105c0b91939081e75a8fa9026e3eba0ebc06b06fd07562618bb8837b008c14540ef81de090209fc5bd0001045e8168631027e045c0c141bb8a8e150461341b9a3d241f414741b5804622f2001c73f099e000a0d7cd8b07ee3c5a0c9ccf51676014a051c1d70db2412c05140d9a31603b46f840918a16168c6b9407d8c2e1c2422140258172064c94f8025050e42940b280d900fa3dec048927104f502460c9929f004a02441db407d83260c5c94f40258c860d1401190a5035e0bf48478025000201f40c741af84f60d140118287214a423c0b280d9062622f20d4c1a9050e008c852819300fa322401f808119ea019c1db911b00b20a9437582c9070506a614390a502ca06a406cc0d91cb106a60c990a500460064143803d007e007c03c802702124a7c32180b9027a087c9ad40d987e6392205ec20b0429024604882a1214a0bf4021802300fa036c44d80bc8123429414380b902d24a7c17e8643012204f478d935b05ba08dc10f40918172190c09e87b926b501f614390a502d24a7c03e809101b206a40d740d9850e42940b4824f00fa024421a81af055a024c8bd8267057a0f2c3d24091850e42940b48435087603642ad82ad103a0e8a03ec0230032429403e8079016e009c0848643050e05a494f8091054e09ec8478315036902461438091214906be0118019214a01f403c8287086a024c01381090c8605a494f8165211e33d48958273030a0ab417e81af036a19a418b8e5922ea11bc54141b5850e42940b4929f02ca008c45e8f7b043e39620d7c023035e0c5c45e924f17b106be0118e5922ea11bc54240d980460064852804300f20a1c21a8093004e10ec0af929f0352036420c8c89211e4d7c2b240d981b208d42b98c89211e15920d4c023003242940218079050e10d40498027021210ec32181ff05fa059413c84f122f6166c17a841d059a0b4c2ad8a631cb20c5c10f935b185a09fc560419384da0a1a0c4c00d02a1061e2be91390fc5061644b862f05b24c120b6c0b9027905660ea811b0499026e150809a82a70c5418c4151822a0506035813e8017054c0058772827b33d497d41398b8206ec958412b86120c5409540a38a9221740518dc2818b008c0358019018900860b6802081674d7c09e8169074e45241aa835d00d602cc3c38ebb0046036c0358185003206bc87281b9118e04e421084870282226410884f500860f940a8414181d63f0c7318fa11bf20cc47b2413980d606140118141117a04e472c84c7064d0506035818500462264108888b09ea010c269932107ca1aea09ec3a706ba032423d806b037e1e1c833914906aa0614011907b10ee00048718fe50576429209dc0fd1c7a0c1c71540fd861a0c74785406b84ea050413a935f027a06a410385a5004641ec09d801902ce058c0ac806b096e1e8c03480d480d704f409d8275030e008c0b081a9040e169c0ac818902c6059c1d3806b01f906260da8887055e0f440c9406b835241ec035806301a901ae00a8159027a06a410385a70046058483d8603110e01ac0c49140830f09d40d4813b027a008c0c383a104ee059c0b1815904fa41ec0b082af037a035213ec27507420acc064827484ef4d7c13ac1a9003d07de346909883530d7409d813d26be07dc1e8912b077e06d40d981a9073a1bac21482c904ae42542d5843883ef07dc0d9912a83ef0edc0fb8275180a04ec09e8185036a06a413e82570c521d3c365843683ef09d49af813b027a451c02885a5076e06d40d4827d03ee411c14780d483ef008c0b081f684eb44ac13a813b26be0e740fc91470b520ce213ad35f035205940fc91470b4a18fc12a424980461bca11dc31510a5037e06f8ee6826f12d409b4147828e135a114c0b90475025e017809680f7074403d42058d4621ea0bac31511b10536011834e80ef02e403b411982323afa095c303062e380a082ce35063e3a5206bc29f08e20532007c12b062a003a029c10516be014c0c28a9a80a704145af805301ae2d8a029c10516be05d457d805309020b7a029c10516be01c45b3817515f643742aa8b5b06ae014a0bacbd1020a11045af410582ea04141148b671536)) (q (ReplayFast.packedGroup 6 0x2148ed8064810b387c17f406580460064012825b15a9015600c85a50ba606e417f845b047d009e02182fd02ca058c4358067004e020492d86a304e6016415082c504d9009e8ed807910d6058c0b2802302c2010c00c805500ca10ec21a81350e9e009c1bc8451021e0faa032c05502ca055c0358043022d01560b1886b004a01e4033806b004605840218019211e402c24386e70e2209dc21c813504f5012614b813c808f190c0c9403f835e3c42015c681054e41dc01582470412169c14b8049004600fc1dd824d0afe233c3348226807f0a9c8ca907680570a9c10485a520ee008c024816103ce095401580b50aad00ae0db80cb160e48441f0822a80273dac01d80131e9e00ac7b48055008e01546c8803b013a3dac01f80df1d3a00ac7b480131e9e000c76680650eb641342c38421011a3d6202ac05500eb38f401d809d1ed600fc06f8e9d00563da40098f4f00060acc00f8421045a3d641a19207098a1d6c7b28587011900fe0168f29013e00ac7b48f6b0076004c7a780031b2241342c384211eb2021405c808d0e66048a015c02d1e5200ec009809d000614dc0158e3d007e058c0458438807f00b47948f6b00761b1429b86d7005638f40118ecd007e00040b18a1d01da364201fc0131e9e00ec209879b0e5600fc0168f29006e08b41258d7d1b2100fe29b80131e9e00ec04e8f6b1d3a037c03a8d91047a00fa03ac02b1c7a0156016825c80573dac01d80131e9e132c04e8537024a10e40ce84911dca17f404c81bf00aa1b1436b85510a262b1486d8388802700ec04e8f6b0006008c0098d9108563da401581bf113a1b5c36280ed140900ae001841f1eb210ac7b4803b002636440158f6b017203b410680751d3900ee6f18003007610b47a7408d8b921ebc3fe81b28117375c0e14075804605846f185eb102e4882023cd9100060f4c2108f59052210f4456403f87a63a747b4887d108900ee0238002805b0d141db4003800600b418086430566022a016c02d0026008c01d822d035100ee016803f00263d3c0018e9d1eb6008c0e08373004a06a401e805f02ca009c71e81691e52301401d814d02663d8426e80e3023500b67b58003005a094403a402d8c8600b493686431b22000c74e80b904ae3f3c09e84951f9217ac2138f5881173f3c09e40758c8600b6083868500070edc011802d1bc6058403a80031e9d01d60168de31eb6008c009907b00a230ec3218d91045a3f3c1518ecd01e63b9415b825f147e22347a8402d805a058c93685d3239900b671e802d00063d847a7907b00ea03f41a9903a800738f4808879b0eb6022c13c87911d3a02340018f2904961ee478586431f9e002c000819280eb3d6c0118074811b0f4c936408b87a649b471e90110f361cfc267802300063ca434e8f6b1d3a0c7c93882850602022c04640559c7a004c7a78055090a3a7202ac0031e52004c02185d7049605a42d482131c7a00b47b08f4f0f723c2c09081a32135000e71e80131e9e40443cd831701e201547b480e904a6066c00140e980263d3c80887950fee3dac7ad82d11ed10156078805501d103c671e80131e9e40443cd875b04523a72074c0131e9e38f43dc8f0b068a008c01680f11ec2378c8a8855d05fa1b8c074405580aa040471e405580263d3c129803700aa059408681891e1504361a28f650fe6130c404845682033dac05c80131e9e40443ca87f70f2e1f2c3cd87330f261e743dc8f0b005a3d842678253006e117c1a2802308423d642f59183010a48dc8f29253082a10f431a86c30a2649f485c923b1eca1fcc268850681e3008c7ad831700eb3f3c078864314a100b60168d91013e01d4794409f808605a4125814080eb00b46c8801305da3d3a02ac5c71ed500b68ed810d1e9e087c79490110f261eec0ee84d10f361cac39f802d00da12f41e4828d026203f40058ecd03c2015438f809f00ea49b40e1822d0202094c04284471eb1027e04f825301e63d6a0a0c01300460f32026c115009a0502023cf6b0b9210bc7b4802307a621f41229021008d09760b18f2884a7008c6f181611c7a173480887950fee091605c842f08463da47ac91ff1ed5011e12e9011008e3a72112c6cf1fd906a601f9321035107d60fa90fe801709140054205809e05420fdc6151d7107d61218d9c83e741840478e58831f117c12b828b031d07c63c182ad04d2483a0aac1551a2906ce01186f683630a540d88564829f053c6b084c71b29067e3a584c32241053e26188608273144c983832f0a7a2a72087c017029e07c203fc07f1d7d041e7e78192817f1b1c7ad408f805e3d6c04786c71f65023e7bd91db1d6a3dec13f802f011e476c1128107086211847d98425239a171405f41079eb6023c8ed8225020e10dc2308df1021e3ec475b81fb033e1d5c0f9878d01060e5c778836505664252087c08f23b6041c2308f5b044a3ad46f892070eae1e347d7819f0731041e7d9808f084e3d6c8ed8225239a171475a829b017f177c3aa87f70c1e17ac7ce408f817e0d7482d8589011e3eb205fd1db040900be7bd827f005e043c05f827504a502fe0eb80b9009e190c8e685c523b609d405f81b30862109c62a813902ca095c0c98d6f1f5e07d43a887bb1e363ea47ce84b50ca102fe13a81070c86476c13a8281084a04e40b282570326036405f4107a3b6) (ReplayFast.packedGroup 6 0x18ec74a8425006b08b45d38ddb1e8e00d428e40bd9d2a02f41168142817b02e47a280651bb61a8c2188f470af61b142608c7700e231fa032c5cb048100de01b8e95084e10946ed8f4700ca059471a40658d8a0c7c0674037806e3cf41ec85a90656059402280bd0122190c26981a702420192048c59301221b9c14140bd88623a540b28e35063e3cdc6298dda806f059471a8037086202f474a831f023a3cd46298dd8823b2e9c40540bd9be20724748403782ca04740228437006e08b405e800705aa0a4c0d380a8823b086c71a40d39b1e07140b28d8f1e92047412786a31e8a10ac216841f0256014c0b8805501a600ea095c11d0001044e18f8e34819f1334067404784ae27dc023410187da27da070c23901c103a6202824280c7074403140e7845a06f2070c14701cd018e031818281b307440cc40cf8b9640a41549122816b0ab409b81f0813b0f0418e926c812b007c1ae801f232a1a0405c815c810b0034035815b012a044c067812d0329020e18b83c080eb3d1411d826680cb04ac0da40559bb61a646fc403b9e8e1a647df4015849e006412a400581fa007c002825904c6005404e82a501c204041c9803a802b019432181930292001402a8065003e03f41318259002a1dbc1c9801f01fa098c06c8fcf016a04e40944065803e03f4002826304b2117c3b7839305ce33d402980e1032601d4014806516c203a427884fb03462d5a032ccf500a6001412c801f01fa098c22f86690edd015600f80fd04c60964032808500aa05540414075800a117c00f80fd04c609643b78393002a01d405a815907c23cac0574159803e03f4002826302730ed41aa813681d32a743a28b60816b03f4006879f022a30f405a822106aa07da03ac01f0566192403a40e1a27e03f2002c01501fa007c074817920b2038413e8005055a002c00c8f2a800b03a432180fd01d205e421681cd003e031c217888d000a040c28440e981fa05dc0748159003e223425180251dde0ab407e82b50172109c2188f9d1f5e04e43764159a0f6037207dd0cb114e2b341db40dd81fa05dc4468158802b03f406e801f04ca005400e882702f205dc44684a301f6009410283e081fb019c00f80fd1a9e0b6a0acc4a30049005e17b82f9002e489209bc8c7058219f2080c1010edd02f600c822d017900de7a38e351e8604dc74a4023804600da0a6c023031d049e0938210828b049c2504141824e232a06bc02301ad04f609381588153008c05441358046299a037c02300dd04ce01182e48263008c0bf40e7824e039a096c1270e69048e01188ce8237049c2994117804622c2087c1270b29043601181ec820f008c40641018046206a07ec0230fd103c609384fe81df049c1bc40e9804615d2071c1270be1037e09381c681b7049c2cc40cf824e0642065c023265502d6093849a8147008c426409f8046212204dc023146d02660118a4a8127008c523408d80462952045c023149d021601189f48107008c5074079804627e203bc023146901960118a1680b7008c5354057804627ea02ac0231439010e0118a848057008c51f402780462a0200cc04300b644ac02a816900560bf480586e921321c448ca80270046019400c8057062e0c0c03c824d062e0734602822d011600dc1cd82f905ee16c4979843d1b5e385c7338e190bda296c04180770ed6393c39480ef2306394a03cc2a1044a38aa02bc05b008644ac00c805502d200ac01382fd23b638d41868f3120221e4c3b28ecb1e92376c7818a5b1dc60a841124037844e19a42bf401980b60bf402a81692256006401b82a120161ba484c903b180a009c8ed8169049a008c43c81e8806f01540b482fd00b6301401180432256089412688ce803301948ed805b180a44a401188bd00aa05a4895802b004e010c17e801900f239647158daf1c2e399c7248487089a11240f28037087a170c7278e530212015a03cc01900f21ee478d848705720a3203ccf7b1bd23b3c7888f89090e1134224803303c2042c21e8f711eee015e02b81d280cb0154042811b0212016c602816902be08d4895900b0e22008c00c87a5094e0eb415082fd0dd24264580804300f2064437582cb00561bf4894919509e2009c0c2808b117a02340328dd51d923c8c7158f1d1dbe00cc25e833d14b5019601181e501262b040328a508127008c036809314aa291452389fb039628d4192812c8127467c0ed82d90fc61f845588bd917961e8482480cf09aa0a34204408d80b60bf4013805502d244ac80586e921321e94580808b010a046c8ed890480cb254c032408b920e0c5c1818e2a810b476c17e805b201644ac02a815f046a1c4401180190f4a129c1d682a102d21b9c37580270422024c2ff81ff010a123c27c83db232a301489482cb030a00ac37e84f100da10d422f84390a6e061a042c05b225601540b482fd20161ba484c87a516021bac8948c05004616c406191eb23b60bfc01240659806028c61a405b80aa05a4013804305fa008c06d820100ce0bc41db82a10252226c3f8405580aa0edc17e800100aa092c67a906510ed015667a804305fa008c02a869d049645e406d889b00ce0ea41c140558056009c11c84ab0086008c00c8067211e05bc7fa83bf028a126c37580551fda026c0218023004e08e4033908f09563fd40b781450032126c1df86eb00b6))) (q (q (ReplayFast.packedGroup 6 0x2cc037408b85c2012203dcd4f012901ce5718009812a01ec0048d4f17fd002603d8095001202cc55c4009812a0164024906300f6022c49a87e1100e41243ef82b503b61c2402890cb19ea44ac5fc8009070a1ab40398dc3171a1e2c807867b0cf23ae2045c04905c22c4203dc09500f6022c6a7804905c22c8a045c09500f602cc024808b05c22a32045c07b012a432c02c8049056a00b4028807d05c22c4a03ed0630fc2201c82487df0f0a076c3848dc3171a13543c591a50142042c19e924280e71e14384807280f7025486580590092418c3f0880720921f7c15a81db0166353c8ca80090cfe1e14016805900921c240288c1d12822aec60080739b8646945c680310f16199432681fa802b0d7400a402d80e6007c05c8073005a047c89583ab232a0572039c02d016633d46a78009211a2b12016c02d030101561cd912a805b00b405c805516ee007c57180f080ab353c02a8667011901560168049032e0b8402a8b1100df00141ca405586ba402c3338bff042e0152016c0590a02076402480510a8e4d3c3f090490fbe1f343f1880f0f8e1c24037802d00e602ac1a2866719120edc046900b070a0e6c16c8c0717b205ec7ee81a1024a12f407081e310263094615814b01f605ac0938065089a06343d2407380de012402c81d900a2151c9a787e3101e140403d8d4f00e501ee33f834b039d01ce3338b2280df01640ec804900a2151c9a787e3101e140434b805900921c2405c80ab068a1a040ae402d812a353c01680678736432c89580fc805b1a5c016867f07620164280854700921c2402880b902660b8416c8667180e3044591817b0c2e034403e912b06ba20a48c986ed070a2ed41928fd0805b01bc0168073223a03c41d48697009204cc333806680e702e45c083a90cce30aa037c66700b2076402480510a8e4d3c01683850fc241240be81a10fbe1f340378459081612f428c406f817201bc1d48106805b0164280854700b207640248051269e1f8c4078709005a02aa037c049011a019e16c8bd88093037c05c804900b2019c05f806f017a029c1cd83a7019a082c067406f80b202e40248067017e44ac05e80a701fa432c066820b0166033a033c0b91a9e012202cc05900ce0d146448c3119ea00243338c1680cf019c0658b1d05c2022a033c35d00ce4654037406780ce363c0458073163901be60b86810cae30c2033c067182d017e7a2806d000e0f4c02f87d280cf33d40758f4500da001c0b284cf1c69016605c8b8280a303cc23880df00e20234370829280871c74919403d88063cc201cc3171c29009e40f824c80370c7c7244003885a0f4c001827f0862006c00f8faf0192009c1d480c0804f4374081401b86ba014405c842d07a6000c13f84270862012c04782f3082e16942e285a9003601ec42a8027007a0cac04a8091019233d428890191f663ad472c85df00721d6439e8043049e08dc0a290eb027a0424353849d056a0af409781bb1181010e04080fd00b2083a013ccf5211e0d9a00dc08f04fe081a001c051012e000c2138431085a03040548459003605940b4806e803703f401381eb0085000e025842d0862109c0288095054a025c00d80e70152047400180d70bde094405690d301bd006e1e9806d02ca02a4033801b02d2001c2f7832b0236054c06f4097885a10c486e401b817235bc31d917508c63e8c77c801b0f21010e1be86c50161004607680111fbe0b8a013c02708de11c404b4027808611b4013406780ce029206ec06701b9008e0338022823b019c0a6411b80ce05b2086c067032501be033806e820f019c12440e780ce039a07dc067026103ce033838081e3019c09140df80ce06d206bc0670291034e0338106819f019c56040cd80ce300a065c067185903160338bf28087019c021402b80ce00aa05fc067186902f6033894e814f019c4a9409780ce327a028c04700a1021e4fb8086810b0ccc00b406580ce128a02ac06700c9011e17780fd05460a9c46d85a50b52229c07d83bd072a1bac8e4400387da000c6b78054800709e40018fb307da496404784330eae1ffc2e883d3024a07cc0b38257008e3f4407e8315111a12b407c84dd017e3ea444292fc80070fb400180850719000e1f684270862000c04280670b9e3f147d18da706fa025c1e387591f7a1f6c25a851502da11b42a640038b9e0324218842707da1b040428fc51f46369c36480f3012e000c0868751054a144c3ce91e71df1021631d805480cb2f6404682d91869016e15e808480ab059c023403b811a022c02b878b012500de0d6900c806b223407e40079e62363c00c8d8f1e92034c01b8f3d017a00ec213803b000e3d1421285050a063a5401a84710b1e016a01dc007045a00ec7a2817100aa3cdc14e80648077190c06584310d2e3d1402284d30f32029c06280cd07de00ec06784d31ff64d640e680df0a5e03c485780d6819f1bc4685811b0405033622a86f522d613d2065c4310b1d001e00384310c86163c2138045014b02043cc84d2800f190c06680071e8a011405280cf029613b437a80cb09a5033e34b84f4819b001c7a280cd1e6605c402a8f37087e0a749578c52817b034c7a48d8f017a033c79b8045023a048431280ca824343c4352912d0269047608e84250b1e134a08ec00722f603f2067cd8f1e9202f479b8f49084e) (ReplayFast.packedGroup 6 0x144004907b002a008c150804c802f00240068019002241ec0168051103e0132006ccf5002200e4006800f009e014c0448086802300448954015a09a0c4400b4011807e003c0088015003a00640ff80d50086107c15091f5008e00340a0401d802200fc00780050046058c0ab800903ae01042748cf500ea423c27a4011807e003c00a801103fe47d41508059009a075c1a04011802a00fc008800f001a012c0eb8341009a0a9400e401180d2003c006816302ae00ac3cf80db01de03fc1a08010807f0d7401f801900ae05ca02cc2a10032095406a915711720e6c10e405786ba00fc8ed803f0012006402b80830531015e01f8009003209540168335008e375c0ff806903fa1794087912b003200b46eb84390b0e455c27283350bca138c06c8a5d0361006e01892d5003500fe1ae80398072002201ed0d318420bea011c03f0032035200bc03d0032005a00ec01d0045015689e8022800b001403f4051856a03f2027c005097d013644680228097001408c403f800a0d7a01dc4ad004500c68ae8022805f001451c4021800a1f0200fc0051add006e1658022802f001474a4011857a008a003c19b04c1001601f801f0022001400381ef001208f49434011802e00bc1d480110172002401d800f004200c400d403b801202e401f800503de382467a934d108900be0088009005e003c01d402f801207bc01f882319ea014c08b8005000e0c7c6e380ed1b51004601f8011016e031c001804b085a000c218858f07a6035c017404b800e038a008c1ef07a600fc0868005001201340078cf500a6012c41183950ef62d3c08b8473005e107c008404d8012001485d404b807e03f2021d0ff01d207d487f83f91b3500fe00381ef102100860048005000e22a4422875f004100ee0f78007000a006c9438031880600141858f10803b0ab415e81110431006e47480058076001c0f7801b13ee423c340801f26be001200dc03b0036001c018804b0006007c07e90cb010a00741aa8c3d01c500c601d803f0062007a01fc03b007e007c1da800703de0e6c1f080b4807f07bc1374031800e07bc3238031187900ee00b801b03de001c12b82510c96002401d803f000610b4218805700b100ee00d81ef000e095c12883331602013c08a803b009900fe04a81ef000e095c128833303e20ab415e80ae8037006c00b403b87a2180a00dc01b007630f41b8803f02ee003c08a8007001a226c7e580d4807f006c01d803f009a010c07e404d9fbe16c4580822b00c2180a021c00703de094201fc00703de095c07e403b8036003c003903e8063003c81f401b806200ec004801b0172001c0f7803f108a08f446e403f829e062c200842f03a900c600d80090076001c0f7803110da0c7c05d819f068500ee05c801b009a002401f803b0f623f2c19980e5160219aa01dc03f000e07bc0218845063e00ea021c88f10f100fe45a8007800e005e004831b0025001e01f801707a600240368163000d005e00481ef21a6010c01f8009002e014402a842d0862015c086835920760166117811a80af0c7c8ba4055808607bc04a864706ba0d54174405182d2010e01f800900da0f4c003c315000d00fe01f816902c602e400b801b033e211200dc01b001100fe0f780510086055c04a802b001e002418a805f01b602e4004801703de0c54167803e80870144021800880a30134020c04102a1013600483150225010e0f781ab061100ae3048214802f002411681ef00020174040804102520d548e3801f02c60d548658009002e434a011ccf5005601340218022809b03f4004912900562fc433882308047008c5fb4043804600ac02180b3156e03f402a8be106ba0edc1c2800918e208c2021c02b004602e45ba402b8e22402c07e4023804600ac05c80f68057008c01580fd016601e402a8009013611b430040238046010c05980b916e5008e01180431569008e00480230cd20312011c00926aa1b0407e80230cd201545ef403b9c2a385c1198d66804f2dbc56b400f801e0252008c22300c9003e00780271a9e000c0b383b701f2423c0b28009001a07e408085d501fa01bc1388858801f353c67a8167077e423c006806b1fd60594004802703f227dc043800500de045c00780c3002209aa013c0190076059c026802704aa03f2026c01904aa496a01dc167009a002400c91db007603fc03491570bca4a2c271805b105500e601c810480930c6c35a40438cd2002201ecd8f007a3d1201cc315007100fe4198175108500ee07a8303007d00b601680f480630aac7e1402d862e0baa004c02d22520022016c0d30012423c038802d00620b8401d835d164500ee00480430cad00c6004804300e2195c05f402d8012010c0048071011a195c04c4009812a353c039809500ce0024046804900a2016402b90850fbe1e142a4802d0146027c38480b9012600ec0bd838f034a17b41e786050c6e00c401991a50c9e47ec085872d0eea44bc3f6402d801202540168d4f011900b602c800900e6015c04a804900a2077c04990cb073601dc16b912b07d1002602482d9012a00240168d4f17b100b6004802d01f901ce0598094805b0254059912b0736002402c802d0092014416c8ab11796152403e4009812a00240598537012a00b402c8abb0a7a152460a8c1d0d6641b2004c09500f601cc004808b00df)) (q (ReplayFast.packedGroup 3 0x3400882b30006003c0b1806b009600140098051018210b42138055027e0e4a001c00100120124009400180220054000907b0542000c007803501a9000e00082a1002241ec023801504f2014406e804d004600943f5880105d62ecc2c385ed0066001c2844001802a0044001800f009600140eb884700020434028801f00c6006a001c015001a0044028801d000600146bd904f009a1aa400d4003802a007400b800d0006191c1da8355016900768698008802f00240068011009600bc01090d3209e0144018803b0a16019200ac009001a004400c816905aa058c0148023008a0d5401e400d8022003400c8017001e) (q (ReplayFast.packedGroup 1 0x1694023907b0032003c06a802700d62322000c011001a000c83d80190002002409d8389013a002c028803100aa00ec032850b006e127a001c0010012) (ReplayFast.packedGroup 0 0x12a0044001800120ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29883 : (runProg 6 (evenMask 217) (s29883,get4 s29883 0) p29883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h52 h58 h76 h88 h90 h96 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z911 u90 90),Z4764,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1831 36),(R (R Z5525 u90 90) u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2755,Z7038,Z2755,Z2755⟩⟩,⟨⟨(R Z190 u100 100),Z4130,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1081,Z4900,Z1081,Z1081⟩,⟨(R u102 Z2071 102),Z5853,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3031 63),Z7218,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z401 u80 80),Z4302,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1290,Z5209,Z1290,Z1290⟩,⟨Z2254,(R (R Z6483 u52 52) u116 116),Z2254,Z2254⟩,⟨(R u63 Z3266 63),Z7573,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4488 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u95 95),(R Z5335 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2477,Z6780,Z2477,Z2477⟩,⟨Z3581,(R (R Z7756 u52 52) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R Z4785 u90 90),Z960,Z960⟩,⟨(R u102 Z1952 102),(R Z5574 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2834 127),Z7097,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨Z1107,(R Z5074 u90 90),Z1107,Z1107⟩,⟨(R Z2130 u106 106),Z5871,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3120 u122 122),Z7248,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4348,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z5233 u90 90),Z1341,Z1341⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨Z3318,(R (R Z7627 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z694,Z4632,Z694,Z694⟩,⟨Z1534,Z5394,Z1534,Z1534⟩,⟨(R u49 Z2522 49),Z6870,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3654,(R (R Z7809 u52 52) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z987 24),Z4811,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1989,Z5695,Z1989,Z1989⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7128,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u102 Z288 102),Z4208,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1171,(R Z5112 u90 90),Z1171,Z1171⟩,⟨(R u58 Z2148 58),Z6083,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3177,(R Z7285 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4395 u90 90) u106 106),Z512,Z512⟩,⟨(R Z1392 u95 95),Z5289,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2355,(R (R Z6664 u52 52) u116 116),Z2355,Z2355⟩,⟨Z3451,Z7674,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z727 15),(R Z4668 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨(R u113 Z2539 113),(R (R Z6914 u52 52) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3706,(R Z7844 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z4877,Z1046,Z1046⟩,⟨(R u36 Z2035 36),Z5834,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u58 Z2971 58),Z7163,(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4256,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1201 24),Z5189,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2219,Z6215,Z2219,Z2219⟩,⟨(R u63 Z3238 63),(R Z7421 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4420 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5309,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u102 Z2389 102),Z6738,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3501,(R (R Z7720 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4710,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1772 36),Z5453,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2634 113),Z6987,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z4769,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5559 u90 90) u106 106),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2771,Z7043,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,Z5057,Z1085,Z1085⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7224 u52 52) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨Z1296,Z5218,Z1296,Z1296⟩,⟨Z2274,(R (R Z6523 u52 52) u116 116),Z2274,Z2274⟩,⟨(R u63 Z3272 63),Z7583,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4496,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5339 u90 90),Z1506,Z1506⟩,⟨Z2492,Z6808,Z2492,Z2492⟩,⟨Z3595,(R (R (R Z7766 u52 52) u116 116) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z967,(R Z4792 u106 106),Z967,Z967⟩,⟨(R u102 Z1959 102),(R Z5579 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),Z7102,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1123 u88 88),Z5084,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2135,Z5991,Z2135,Z2135⟩,⟨Z3124,Z7260,Z3124,Z3124⟩⟩,⟨⟨Z466,Z4360,Z466,Z466⟩,⟨Z1357,Z5244,Z1357,Z1357⟩,⟨Z2338,Z6607,Z2338,Z2338⟩,⟨Z3326,(R (R Z7640 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z703,Z4640,Z703,Z703⟩,⟨(R u96 Z1541 96),(R Z5399 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2527 113),Z6888,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3665,(R (R Z7820 u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3993 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R Z4818 u90 90),Z1004,Z1004⟩,⟨Z2007,(R Z5818 u106 106),Z2007,Z2007⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z7134 u52 52) u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u102 Z293 102),Z4232,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5125,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u58 Z2153 58),(R Z6095 u118 118),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z3196 58),(R (R Z7329 u52 52) u116 116),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4404 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,(R Z5294 u106 106),Z1398,Z1398⟩,⟨Z2364,(R (R Z6680 u52 52) u116 116),Z2364,Z2364⟩,⟨Z3460,(R (R (R Z7685 u52 52) u116 116) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4680,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6933,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,(R Z4884 u106 106),Z1057,Z1057⟩,⟨Z2039,(R Z5840 u106 106),Z2039,Z2039⟩,⟨(R u58 Z2978 58),Z7175,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨Z353,Z4264,Z353,Z353⟩,⟨Z1236,(R Z5194 u90 90),Z1236,Z1236⟩,⟨Z2237,(R (R Z6224 u52 52) u116 116),Z2237,Z2237⟩,⟨(R u127 Z3249 127),(R (R Z7450 u52 52) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4442 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1468,(R Z5313 u90 90),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6749,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3521,(R (R Z7727 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4720,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),(R Z5492 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R (R Z6998 u52 52) u116 116),Z2700,Z2700⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4776,Z926,Z926⟩,⟨(R Z1893 u38 38),(R Z5565 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),Z7048,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1089 24),(R Z5066 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2095,Z5861,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z7231,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4316 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u58 Z1301 58),(R Z5222 u90 90),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6547,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7594 u52 52) u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4508,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,Z5349,Z1517,Z1517⟩,⟨(R Z2503 u80 80),(R (R Z6836 u52 52) u116 116),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,Z4797,Z972,Z972⟩,⟨(R u102 Z1968 102),(R Z5583 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),Z7111,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4192,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1127 u118 118),(R Z5088 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2140,(R (R Z6020 u52 52) u116 116),Z2140,Z2140⟩,⟨(R u63 Z3140 63),Z7273,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4368,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1366,Z5252,Z1366,Z1366⟩,⟨Z2344,(R (R Z6620 u52 52) u116 116),Z2344,Z2344⟩,⟨Z3378,(R (R Z7649 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z707,(R Z4650 u106 106),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5404,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6902,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3680,(R Z7828 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4823 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2016,Z5823,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z7147,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4242,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1185 24),(R Z5174 u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2189,Z6151,Z2189,Z2189⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7367 u52 52) u116 116),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4410 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5299,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R Z2373 u38 38),(R Z6695 u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3488,(R (R Z7702 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),Z4690,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5425 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6959,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4042,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1071,(R Z4888 u106 106),Z1071,Z1071⟩,⟨(R u36 Z2049 36),(R Z5845 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u58 Z2984 58),Z7191,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4286 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1273,(R Z5201 u106 106),Z1273,Z1273⟩,⟨Z2242,Z6311,Z2242,Z2242⟩,⟨(R u127 Z3254 127),(R Z7472 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4456,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1478,Z5324,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6755,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3546,(R (R Z7738 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z875,Z4728,Z875,Z875⟩,⟨Z1817,Z5505,Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R (R Z7019 u52 52) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4781,Z949,Z949⟩,⟨(R u102 Z1899 102),(R (R Z5569 u90 90) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R (R Z7079 u52 52) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,Z5070,Z1093,Z1093⟩,⟨Z2109,Z5865,Z2109,Z2109⟩,⟨(R u58 Z3087 58),Z7241,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,(R Z5229 u90 90),Z1305,Z1305⟩,⟨Z2317,(R (R Z6559 u52 52) u116 116),Z2317,Z2317⟩,⟨(R u127 Z3298 127),Z7608,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,(R Z4624 u106 106),Z688,Z688⟩,⟨(R Z1526 u32 32),Z5360,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2510 49),(R (R Z6845 u52 52) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3639,(R (R (R Z7794 u52 52) u116 116) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,Z4805,Z978,Z978⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5636 u106 106),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u24 Z2874 24),Z7122,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z284,(R Z4199 u90 90),Z284,Z284⟩,⟨(R u24 Z1132 24),(R Z5102 u90 90),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u58 Z2144 58),Z6059,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u127 Z3163 127),Z7278,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4376 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1381,Z5257,Z1381,Z1381⟩,⟨Z2349,(R (R Z6644 u52 52) u116 116),Z2349,Z2349⟩,⟨Z3415,Z7667,Z3415,Z3415⟩⟩,⟨⟨(R Z718 u80 80),(R Z4658 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5410,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2535 113),Z6907,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3686,(R Z7835 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z4842 u106 106),Z1023,Z1023⟩,⟨Z2027,Z5827,Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R (R Z7155 u52 52) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4248,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1192 24),Z5183,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2212,(R Z6163 u118 118),Z2212,Z2212⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R Z7389 u52 52) u116 116),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4414 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1428 76),Z5304,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2378,Z6718,Z2378,Z2378⟩,⟨Z3495,(R (R Z7709 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5430 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2608 49),Z6976,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4122,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1076,Z4894,Z1076,Z1076⟩,⟨(R u102 Z2060 102),(R Z5849 u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3019 63),(R Z7200 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z383,Z4294,Z383,Z383⟩,⟨(R Z1283 u90 90),Z5205,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2247 36),(R (R Z6440 u52 52) u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3260 127),(R (R (R Z7486 u52 52) u116 116) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4468,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1483,(R Z5328 u90 90),Z1483,Z1483⟩,⟨Z2454,Z6769,Z2454,Z2454⟩,⟨Z3572,Z7749,Z3572,Z3572⟩⟩,⟨⟨Z888,Z4753,Z888,Z888⟩,⟨(R u36 Z1823 36),(R Z5509 u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2743 113),(R (R Z7028 u52 52) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z912 u90 90),Z4766,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u36 Z1833 36),(R Z5529 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2762,Z7040,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z4132,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1082,Z4901,Z1082,Z1082⟩,⟨(R u102 Z2072 102),Z5854,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3036 63),Z7220,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4303,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u58 Z1292 58),Z5214,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u36 Z2256 36),(R Z6487 u118 118),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3267 63),(R (R Z7575 u52 52) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4490,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1499 u95 95),(R Z5336 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2478,(R (R Z6790 u52 52) u116 116),Z2478,Z2478⟩,⟨Z3585,Z7759,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z4786,Z964,Z964⟩,⟨(R u102 Z1954 102),(R Z5575 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2837 127),Z7098,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z4180,Z261,Z261⟩,⟨Z1108,Z5075,Z1108,Z1108⟩,⟨(R Z2131 u106 106),Z5872,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7251,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z455,Z4352,Z455,Z455⟩,⟨Z1343,(R Z5234 u90 90),Z1343,Z1343⟩,⟨Z2328,(R (R Z6591 u52 52) u116 116),Z2328,Z2328⟩,⟨Z3321,(R (R (R Z7630 u52 52) u116 116) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z695,Z4634,Z695,Z695⟩,⟨Z1535,Z5395,Z1535,Z1535⟩,⟨(R u49 Z2524 49),(R (R Z6875 u52 52) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,(R (R (R Z7815 u52 52) u116 116) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z994 u52 52),Z4812,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2001,Z5700,Z2001,Z2001⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7131,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u102 Z289 102),Z4222,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1174,(R Z5113 u90 90),Z1174,Z1174⟩,⟨(R u58 Z2150 58),Z6087,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u58 Z3182 58),(R (R Z7287 u52 52) u116 116),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4396 u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1393 u95 95),Z5290,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,(R Z6667 u118 118),Z2358,Z2358⟩,⟨Z3452,(R (R Z7675 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R Z4670 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5415,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6915 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3716,(R (R (R Z7846 u52 52) u116 116) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1051,Z4879,Z1051,Z1051⟩,⟨(R u36 Z2036 36),Z5835,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u58 Z2972 58),(R (R Z7164 u52 52) u116 116),(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4258 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u24 Z1203 24) u32 32),Z5190,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2223,Z6219,Z2223,Z2223⟩,⟨(R u63 Z3241 63),(R (R Z7431 u52 52) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4422,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1440 76),Z5310,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2394 102),Z6742,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3510,Z7723,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4712,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z5487,Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R (R Z6989 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z4770 u90 90),Z917,Z917⟩,⟨Z1871,(R Z5562 u90 90),Z1871,Z1871⟩,⟨(R Z2776 u38 38),Z7044,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,Z5058,Z1086,Z1086⟩,⟨Z2084,Z5858,Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z7225 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u58 Z1297 58),Z5219,(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R u76 Z2275 76),(R (R Z6524 u52 52) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3291 127),(R (R Z7585 u52 52) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4500,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,(R Z5345 u106 106),Z1507,Z1507⟩,⟨Z2497,(R (R Z6815 u52 52) u116 116),Z2497,Z2497⟩,⟨Z3596,Z7778,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z4793,Z969,Z969⟩,⟨(R u102 Z1961 102),(R Z5580 u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2847 127),(R (R Z7104 u52 52) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4186,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5085,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2137,Z6007,Z2137,Z2137⟩,⟨(R u63 Z3127 63),(R (R Z7262 u52 52) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z476,Z4362,Z476,Z476⟩,⟨Z1362,Z5245,Z1362,Z1362⟩,⟨Z2339,Z6611,Z2339,Z2339⟩,⟨Z3359,Z7645,Z3359,Z3359⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨(R u96 Z1542 96),(R Z5400 u106 106),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2528 113),Z6891,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3666,Z7823,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1010,(R (R Z4819 u90 90) u106 106),Z1010,Z1010⟩,⟨Z2009,(R Z5819 u106 106),Z2009,Z2009⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7140,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨(R (R Z1180 u88 88) u95 95),Z5136,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2154,Z6131,Z2154,Z2154⟩,⟨Z3201,(R (R Z7340 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4406 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,(R Z5295 u106 106),Z1403,Z1403⟩,⟨Z2367,(R Z6683 u118 118),Z2367,Z2367⟩,⟨Z3462,Z7688,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),Z4682,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6935,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3729⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,⟨Z1063,(R Z4885 u106 106),Z1063,Z1063⟩,⟨Z2040,(R Z5841 u106 106),Z2040,Z2040⟩,⟨(R u58 Z2980 58),Z7179,(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨(R u24 Z356 24),Z4266,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1248,Z5195,Z1248,Z1248⟩,⟨Z2238,(R Z6227 u118 118),Z2238,Z2238⟩,⟨(R u127 Z3250 127),(R (R Z7458 u52 52) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4444 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1469,(R Z5320 u106 106),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6751,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3524,(R (R (R Z7730 u52 52) u116 116) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4722,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5493 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6999 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z4777 u106 106),Z940,Z940⟩,⟨(R Z1894 u38 38),(R (R Z5566 u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z7049,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),(R Z4162 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1090 24),Z5067,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2104,Z5862,Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z7233,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4318,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,(R Z5223 u90 90),Z1302,Z1302⟩,⟨Z2295,Z6551,Z2295,Z2295⟩,⟨(R u127 Z3295 127),Z7599,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4510,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,Z5350,Z1519,Z1519⟩,⟨(R Z2504 u80 80),Z6842,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3632,(R (R Z7784 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3919 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z4798,Z973,Z973⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5584 u90 90),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2855,Z7114,Z2855,Z2855⟩⟩,⟨⟨Z281,Z4194,Z281,Z281⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5095 u106 106),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2141,Z6031,Z2141,Z2141⟩,⟨(R u127 Z3153 127),Z7274,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4369 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1369,Z5254,Z1369,Z1369⟩,⟨Z2345,(R Z6623 u118 118),Z2345,Z2345⟩,⟨Z3380,(R (R Z7657 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z714,(R Z4652 u106 106),Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5405,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6904,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3682,(R (R (R Z7830 u52 52) u116 116) u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z87,Z4000,Z87,Z87⟩,⟨(R Z1020 u116 116),(R Z4824 u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2022,Z5824,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R (R Z7149 u52 52) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4244,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),(R Z5176 u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2191,Z6155,Z2191,Z2191⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7374 u52 52) u116 116),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4411 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1425 96),Z5300,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2374 u38 38),(R (R (R Z6703 u52 52) u116 116) u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3489,Z7705,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),Z4692,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,(R Z5427 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z6962,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4044,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1072,Z4889,Z1072,Z1072⟩,⟨Z2050,(R Z5846 u106 106),Z2050,Z2050⟩,⟨(R u58 Z2989 58),Z7195,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4288 u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1274,Z5202,Z1274,Z1274⟩,⟨Z2243,(R (R Z6339 u52 52) u116 116),Z2243,Z2243⟩,⟨(R u127 Z3255 127),Z7479,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4460,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1479,Z5325,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6759,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3547,Z7743,Z3547,Z3547⟩⟩,⟨⟨Z885,Z4732,Z885,Z885⟩,⟨(R u36 Z1819 36),Z5506,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2719 49),(R Z7020 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4782,Z950,Z950⟩,⟨(R u102 Z1901 102),(R (R Z5570 u90 90) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2823 63),(R Z7080 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z244,Z4170,Z244,Z244⟩,⟨Z1094,Z5071,Z1094,Z1094⟩,⟨Z2121,Z5867,Z2121,Z2121⟩,⟨(R Z3096 u52 52),Z7243,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u58 Z1306 58),(R Z5230 u90 90),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2318,(R (R Z6560 u52 52) u116 116),Z2318,Z2318⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7615 u52 52) u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z689,Z4626,Z689,Z689⟩,⟨(R u96 Z1528 96),Z5361,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2511 49),(R (R Z6853 u52 52) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3641,Z7799,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z981 24),(R Z4806 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5639,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u24 Z2875 24),Z7123,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z285,(R Z4200 u90 90),Z285,Z285⟩,⟨Z1155,(R (R Z5108 u90 90) u106 106),Z1155,Z1155⟩,⟨Z2145,Z6063,Z2145,Z2145⟩,⟨(R u127 Z3164 127),Z7279,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4390 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1388 u95 95),(R Z5285 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2351,Z6655,Z2351,Z2351⟩,⟨Z3417,Z7668,Z3417,Z3417⟩⟩,⟨⟨(R Z719 u80 80),(R Z4660 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5411,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2536 113),Z6908,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3697,(R (R Z7837 u52 52) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4843,Z1025,Z1025⟩,⟨Z2028,Z5828,Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z7158,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4250,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1194 24),Z5184,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2214,Z6195,Z2214,Z2214⟩,⟨(R u63 Z3232 63),(R (R Z7392 u52 52) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4415 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1430 76),Z5305,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2382 102),(R (R Z6728 u52 52) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3496,(R (R Z7715 u52 52) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),Z4704,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R Z6979 u52 52) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3747⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4124,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1077 24),Z4897,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2064,(R Z5850 u106 106),Z2064,Z2064⟩,⟨(R u63 Z3023 63),Z7215,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z386,Z4298,Z386,Z386⟩,⟨(R Z1285 u90 90),Z5206,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,Z6455,Z2248,Z2248⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7567,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z5332 u90 90),Z1490,Z1490⟩,⟨Z2465,Z6774,Z2465,Z2465⟩,⟨Z3575,(R (R Z7751 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z889,(R Z4754 u90 90),Z889,Z889⟩,⟨(R u36 Z1825 36),(R Z5517 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2744 113),(R Z7029 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,Z4767,Z913,Z913⟩,⟨(R u36 Z1836 36),(R Z5530 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2764,Z7041,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),(R Z4136 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1083,Z4902,Z1083,Z1083⟩,⟨Z2076,Z5855,Z2076,Z2076⟩,⟨(R u63 Z3037 63),Z7221,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4304,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1294,(R Z5215 u106 106),Z1294,Z1294⟩,⟨(R u36 Z2259 36),Z6495,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3269 63),(R Z7576 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4492,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5337 u90 90),Z1500,Z1500⟩,⟨Z2479,(R Z6791 u118 118),Z2479,Z2479⟩,⟨Z3589,(R (R Z7760 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,Z4787,Z965,Z965⟩,⟨(R u102 Z1955 102),(R Z5576 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),Z7100,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4181,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,(R Z5081 u106 106),Z1110,Z1110⟩,⟨(R Z2133 u106 106),(R (R Z5942 u52 52) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3122 u116 116),Z7252,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1344,Z5235,Z1344,Z1344⟩,⟨Z2330,(R (R Z6592 u52 52) u116 116),Z2330,Z2330⟩,⟨Z3324,Z7636,Z3324,Z3324⟩⟩,⟨⟨Z697,Z4636,Z697,Z697⟩,⟨Z1536,(R Z5397 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R (R Z6878 u52 52) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3658,Z7818,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z4813 u90 90),Z998,Z998⟩,⟨Z2002,Z5705,Z2002,Z2002⟩,⟨(R (R Z2909 u88 88) u118 118),Z7132,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u102 Z291 102),Z4224,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5114 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2151,(R (R Z6091 u52 52) u116 116),Z2151,Z2151⟩,⟨(R u58 Z3194 58),(R (R (R Z7290 u52 52) u116 116) u118 118),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4398 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,(R Z5292 u106 106),Z1394,Z1394⟩,⟨Z2360,Z6675,Z2360,Z2360⟩,⟨Z3456,(R (R Z7679 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R Z4672 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R Z6929 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3718,(R (R (R Z7849 u52 52) u116 116) u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1052,Z4880,Z1052,Z1052⟩,⟨(R u36 Z2037 36),(R Z5838 u106 106),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u58 Z2976 58),(R (R Z7167 u52 52) u116 116),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4260 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1205 24),Z5191,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2224,Z6220,Z2224,Z2224⟩,⟨(R u63 Z3247 63),(R (R Z7441 u52 52) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4438,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1447,Z5311,Z1447,Z1447⟩,⟨(R Z2397 u106 106),Z6743,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3517,(R (R Z7724 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4716,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R Z5490 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z6990 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z4771,Z922,Z922⟩,⟨Z1886,(R Z5563 u90 90),Z1886,Z1886⟩,⟨(R Z2777 u38 38),Z7046,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1087 24),(R Z5059 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2089,Z5859,Z2089,Z2089⟩,⟨(R u127 Z3057 127),Z7227,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4312,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u58 Z1298 58),Z5220,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R u76 Z2278 76),(R Z6527 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3292 127),Z7588,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,Z5346,Z1508,Z1508⟩,⟨Z2501,(R Z6816 u118 118),Z2501,Z2501⟩,⟨Z3602,(R (R Z7779 u52 52) u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z4795,Z970,Z970⟩,⟨(R u102 Z1963 102),(R Z5581 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2849 127),(R Z7105 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,Z4188,Z275,Z275⟩,⟨(R (R Z1125 u88 88) u118 118),Z5086,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2138,Z6015,Z2138,Z2138⟩,⟨(R u63 Z3128 63),Z7267,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,Z4364,Z478,Z478⟩,⟨Z1363,Z5246,Z1363,Z1363⟩,⟨Z2342,Z6615,Z2342,Z2342⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩,⟨⟨Z705,Z4646,Z705,Z705⟩,⟨(R Z1551 u90 90),(R Z5401 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2529 113),Z6895,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3668,(R (R Z7824 u52 52) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3995 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),(R Z4820 u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2010,(R Z5820 u106 106),Z2010,Z2010⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7141,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z300,Z4238,Z300,Z300⟩,⟨(R Z1181 u95 95),Z5169,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u58 Z2155 58),Z6139,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3213,(R (R Z7350 u52 52) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z550 79),(R Z4408 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R Z5296 u106 106),Z1409,Z1409⟩,⟨(R Z2369 u38 38),(R (R Z6691 u52 52) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3465,Z7691,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6939,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3733⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,⟨Z1065,(R Z4886 u106 106),Z1065,Z1065⟩,⟨(R u36 Z2047 36),(R Z5843 u106 106),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u58 Z2981 58),(R (R Z7185 u52 52) u116 116),(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u24 Z365 24),Z4268,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1259,Z5196,Z1259,Z1259⟩,⟨Z2240,(R (R Z6284 u52 52) u116 116),Z2240,Z2240⟩,⟨(R u127 Z3251 127),Z7470,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4450,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1470,Z5321,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6752,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3525,Z7736,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5503,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z7006 u52 52) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,Z4778,Z943,Z943⟩,⟨(R Z1896 u38 38),(R (R Z5567 u90 90) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z7050 u52 52) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4164 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),Z5068,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2107,Z5863,Z2107,Z2107⟩,⟨Z3068,(R (R Z7235 u52 52) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u58 Z1303 58),(R Z5227 u90 90),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2300,Z6553,Z2300,Z2300⟩,⟨(R u127 Z3296 127),Z7601,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,Z4512,Z669,Z669⟩,⟨Z1520,(R Z5356 u106 106),Z1520,Z1520⟩,⟨(R Z2505 u80 80),Z6843,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3635,(R (R Z7788 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3951,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z975 24),(R Z4799 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5585 u90 90),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2859,(R (R Z7115 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),(R Z4197 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨(R u58 Z2142 58),Z6035,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3154 127),(R (R Z7275 u52 52) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4371 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1375,Z5255,Z1375,Z1375⟩,⟨Z2347,Z6637,Z2347,Z2347⟩,⟨Z3395,Z7661,Z3395,Z3395⟩⟩,⟨⟨Z716,(R Z4654 u106 106),Z716,Z716⟩,⟨(R u96 Z1645 96),Z5406,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2533 113),Z6905,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3683,Z7833,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4825 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2024,Z5825,Z2024,Z2024⟩,⟨(R u113 Z2953 113),Z7153,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4245,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1188 24),(R Z5177 u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2192,(R (R Z6159 u52 52) u116 116),Z2192,Z2192⟩,⟨(R Z3227 u118 118),(R (R Z7380 u52 52) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4412 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5301,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u102 Z2376 102),(R (R (R Z6704 u52 52) u116 116) u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3491,Z7707,Z3491,Z3491⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4696,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1737 u38 38),(R Z5428 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R Z6968 u52 52) u116 116),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,Z3742⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4046,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1074,Z4890,Z1074,Z1074⟩,⟨(R u102 Z2058 102),(R Z5847 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u58 Z2990 58),Z7197,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨Z375,Z4290,Z375,Z375⟩,⟨Z1280,Z5203,Z1280,Z1280⟩,⟨(R u36 Z2244 36),(R (R Z6340 u52 52) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3257 127),(R (R Z7480 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨Z1481,Z5326,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6761 u52 52) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3553,Z7744,Z3553,Z3553⟩⟩,⟨⟨Z886,Z4751,Z886,Z886⟩,⟨(R u36 Z1820 36),Z5507,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2738 113),Z7022,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,Z4783,Z951,Z951⟩,⟨Z1923,(R (R Z5571 u90 90) u106 106),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z7095,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨Z2122,Z5869,Z2122,Z2122⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7245 u52 52) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4342 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u58 Z1307 58),(R Z5231 u90 90),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2319,(R Z6563 u118 118),Z2319,Z2319⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7620 u52 52) u116 116),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨(R u96 Z1529 96),(R Z5390 u106 106),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2514 49),(R (R Z6866 u52 52) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3642,(R (R Z7800 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z982 24),Z4807,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1977,(R Z5691 u106 106),Z1977,Z1977⟩,⟨(R Z2880 u52 52),(R (R Z7125 u52 52) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),Z4202,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1167,(R Z5110 u90 90),Z1167,Z1167⟩,⟨(R u58 Z2146 58),Z6071,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u127 Z3166 127),Z7283,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4392 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1389 u95 95),Z5286,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2352,Z6659,Z2352,Z2352⟩,⟨Z3418,(R (R Z7670 u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z721 u80 80),(R Z4662 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5412,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2537 113),Z6910,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3701,(R (R (R Z7840 u52 52) u116 116) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z4847,Z1031,Z1031⟩,⟨Z2029,Z5832,Z2029,Z2029⟩,⟨(R Z2961 u122 122),Z7159,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4252,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1195 24),Z5186,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2217,Z6203,Z2217,Z2217⟩,⟨(R u63 Z3233 63),(R (R (R Z7395 u52 52) u116 116) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4416 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5307,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u102 Z2383 102),Z6731,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3498,(R Z7716 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z811,Z4706,Z811,Z811⟩,⟨(R u36 Z1770 36),(R Z5447 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),(R Z6980 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4126,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1079 24),Z4898,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2065,(R Z5851 u106 106),Z2065,Z2065⟩,⟨(R u63 Z3024 63),Z7216,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z392,Z4300,Z392,Z392⟩,⟨(R Z1286 u90 90),Z5207,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2250 36),Z6476,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3264,Z7568,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u95 95),(R (R Z5333 u90 90) u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2475,Z6775,Z2475,Z2475⟩,⟨Z3578,Z7754,Z3578,Z3578⟩⟩,⟨⟨Z902,(R Z4761 u106 106),Z902,Z902⟩,⟨(R u36 Z1827 36),(R Z5519 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2745 113),(R (R Z7031 u52 52) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u90 90),Z4768,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5531 u90 90),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2768,Z7042,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,Z4903,Z1084,Z1084⟩,⟨(R Z2081 u100 100),Z5856,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3050 127),Z7222,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4306,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u58 Z1295 58),Z5216,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R Z2265 u12 12),Z6515,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3270 63),Z7581,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4494,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1505,(R Z5338 u90 90),Z1505,Z1505⟩,⟨Z2491,Z6806,Z2491,Z2491⟩,⟨Z3591,(R (R Z7763 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,Z4791,Z966,Z966⟩,⟨(R u102 Z1957 102),(R Z5577 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),Z7101,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4183,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1119,Z5083,Z1119,Z1119⟩,⟨(R Z2134 u106 106),Z5955,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7254 u52 52) u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z465,Z4358,Z465,Z465⟩,⟨Z1355,Z5243,Z1355,Z1355⟩,⟨Z2331,(R Z6595 u118 118),Z2331,Z2331⟩,⟨Z3325,Z7638,Z3325,Z3325⟩⟩,⟨⟨Z702,Z4638,Z702,Z702⟩,⟨(R u96 Z1540 96),(R Z5398 u106 106),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2526 113),(R (R (R Z6881 u52 52) u116 116) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3661,Z7819,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z4814 u90 90),Z999,Z999⟩,⟨Z2004,(R Z5817 u106 106),Z2004,Z2004⟩,⟨(R (R Z2910 u88 88) u116 116),Z7133,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4228 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5120 u106 106),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u58 Z2152 58),(R (R Z6092 u52 52) u116 116),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 Z3195 58),(R (R Z7304 u52 52) u116 116),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4400 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,(R Z5293 u106 106),Z1396,Z1396⟩,⟨Z2361,(R (R Z6679 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3458,(R (R Z7682 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),Z4676,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5417,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6930 u118 118),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1053,Z4881,Z1053,Z1053⟩,⟨Z2038,(R Z5839 u106 106),Z2038,Z2038⟩,⟨(R u58 Z2977 58),(R (R (R Z7170 u52 52) u116 116) u118 118),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z349,Z4262,Z349,Z349⟩,⟨Z1235,Z5193,Z1235,Z1235⟩,⟨Z2236,(R (R Z6223 u52 52) u116 116),Z2236,Z2236⟩,⟨(R u127 Z3248 127),(R Z7442 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4440,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1465,Z5312,Z1465,Z1465⟩,⟨Z2401,(R (R Z6745 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3519,(R Z7725 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4718,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,(R Z5491 u106 106),Z1809,Z1809⟩,⟨(R Z2645 u116 116),Z6995,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4772,Z925,Z925⟩,⟨(R Z1892 u38 38),(R Z5564 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),Z7047,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z4158,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1088 24),Z5061,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2090,Z5860,Z2090,Z2090⟩,⟨(R u127 Z3061 127),Z7228,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4314 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1299,Z5221,Z1299,Z1299⟩,⟨(R u76 Z2287 76),Z6539,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3293 127),Z7591,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4504,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z5348,Z1510,Z1510⟩,⟨(R Z2502 u80 80),(R (R Z6826 u52 52) u116 116),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3613,Z7782,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3911,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z4796,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1965 102),(R Z5582 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2850 127),Z7107,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z276,Z4190,Z276,Z276⟩,⟨(R (R Z1126 u88 88) u118 118),Z5087,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u58 Z2139 58),(R (R Z6019 u52 52) u116 116),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u63 Z3136 63),(R (R Z7269 u52 52) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4366,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1364,(R Z5251 u106 106),Z1364,Z1364⟩,⟨Z2343,(R (R Z6619 u52 52) u116 116),Z2343,Z2343⟩,⟨Z3375,Z7647,Z3375,Z3375⟩⟩,⟨⟨Z706,Z4648,Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5402 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6898 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3670,(R (R Z7827 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4822 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2013,(R Z5822 u106 106),Z2013,Z2013⟩,⟨(R u49 Z2927 49),(R (R Z7142 u52 52) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4240,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1183 24),(R Z5173 u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u58 Z2156 58),Z6147,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3219,(R (R Z7359 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z551 79),(R Z4409 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5297 u106 106),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R Z2370 u38 38),(R (R Z6692 u52 52) u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3467,(R (R Z7694 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),Z4688,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5424 u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6944 u118 118),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3735⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4040,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1070,(R Z4887 u106 106),Z1070,Z1070⟩,⟨(R u36 Z2048 36),(R Z5844 u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u58 Z2983 58),Z7189,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨Z366,Z4282,Z366,Z366⟩,⟨Z1260,Z5200,Z1260,Z1260⟩,⟨Z2241,(R Z6287 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R (R Z7471 u52 52) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4452,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1471,Z5323,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6754,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3536,Z7737,Z3536,Z3536⟩⟩,⟨⟨Z864,Z4726,Z864,Z864⟩,⟨(R Z1815 u100 100),Z5504,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2712 49),(R Z7007 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z4780,Z948,Z948⟩,⟨Z1897,(R (R Z5568 u90 90) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R (R Z7065 u52 52) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4166,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1092 24),Z5069,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2108,Z5864,Z2108,Z2108⟩,⟨Z3071,(R Z7236 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u58 Z1304 58),(R (R Z5228 u90 90) u106 106),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2312,Z6555,Z2312,Z2312⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7602 u52 52) u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z671,(R Z4622 u106 106),Z671,Z671⟩,⟨Z1525,Z5359,Z1525,Z1525⟩,⟨(R u49 Z2509 49),Z6844,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3637,(R (R Z7791 u52 52) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z976 24),Z4801,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5586 u90 90),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u24 Z2863 24),Z7121,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4198 u90 90),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1130 24),Z5101,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2143,Z6055,Z2143,Z2143⟩,⟨(R u127 Z3162 127),(R Z7276 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R Z4372 u90 90),Z484,Z484⟩,⟨Z1376,Z5256,Z1376,Z1376⟩,⟨Z2348,(R (R Z6643 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3412,(R (R Z7664 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z717,(R Z4656 u106 106),Z717,Z717⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5408,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z6906,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3684,(R (R Z7834 u52 52) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4832,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2025,Z5826,Z2025,Z2025⟩,⟨(R u113 Z2955 113),Z7154,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4247,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1189 24),Z5180,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2209,(R (R Z6160 u52 52) u116 116),Z2209,Z2209⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7385 u52 52) u116 116),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4413 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1427 96),Z5302,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2377,Z6713,Z2377,Z2377⟩,⟨Z3493,Z7708,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),Z4698,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1757 102),(R Z5429 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2594,(R Z6969 u118 118),Z2594,Z2594⟩,Z3745⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4048,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1075,Z4892,Z1075,Z1075⟩,⟨(R u102 Z2059 102),(R Z5848 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3018,(R (R Z7199 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z380,Z4292,Z380,Z380⟩,⟨(R Z1282 u90 90),Z5204,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2245,(R Z6343 u118 118),Z2245,Z2245⟩,⟨(R u127 Z3258 127),(R Z7481 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4466,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,(R Z5327 u90 90),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6762 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3560,(R (R Z7745 u52 52) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z887,Z4752,Z887,Z887⟩,⟨(R u36 Z1822 36),Z5508,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),Z7027,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,Z4784,Z952,Z952⟩,⟨(R u102 Z1951 102),(R Z5573 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2826 63),Z7096,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z4176,Z249,Z249⟩,⟨Z1096,Z5073,Z1096,Z1096⟩,⟨Z2125,Z5870,Z2125,Z2125⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7246 u118 118),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4344 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u58 Z1308 58),(R Z5232 u90 90),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2326,Z6579,Z2326,Z2326⟩,⟨Z3317,(R (R Z7624 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z691,Z4630,Z691,Z691⟩,⟨(R u96 Z1530 96),Z5393,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2518 49),Z6869,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3652,Z7803,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z984,Z4810,Z984,Z984⟩,⟨Z1978,Z5694,Z1978,Z1978⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7126 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨Z1168,(R Z5111 u90 90),Z1168,Z1168⟩,⟨Z2147,Z6079,Z2147,Z2147⟩,⟨Z3175,(R (R Z7284 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4394 u90 90) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1390 u95 95),Z5288,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2354,(R (R Z6663 u52 52) u116 116),Z2354,Z2354⟩,⟨Z3420,Z7673,Z3420,Z3420⟩⟩,⟨⟨(R Z723 u80 80),(R Z4664 u106 106),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5413,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z6912,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3703,(R (R Z7843 u52 52) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,Z4848,Z1032,Z1032⟩,⟨Z2030,Z5833,Z2030,Z2030⟩,⟨(R u58 Z2969 58),(R (R Z7160 u52 52) u116 116),(R u58 Z2969 58),(R u58 Z2969 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4254,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),Z5187,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2218,Z6211,Z2218,Z2218⟩,⟨(R u63 Z3237 63),(R (R Z7420 u52 52) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4418 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u96 Z1438 96),Z5308,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u102 Z2388 102),Z6736,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3500,Z7718,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4708,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1771 36),Z5452,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2633 113),Z6985,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4128,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1080 24),Z4899,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2070 102),(R Z5852 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3025 63),Z7217,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4301,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1287,(R Z5208 u90 90),Z1287,Z1287⟩,⟨(R u36 Z2253 36),Z6479,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3265 63),Z7571,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4486 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1496 u95 95),(R Z5334 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2476,(R (R Z6776 u52 52) u116 116),Z2476,Z2476⟩,⟨Z3579,Z7755,Z3579,Z3579⟩⟩,⟨⟨Z903,Z4763,Z903,Z903⟩,⟨(R u36 Z1829 36),(R Z5520 u90 90),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2750 u118 118),(R (R (R Z7034 u52 52) u116 116) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29883 ok29883)
