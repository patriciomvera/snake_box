import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s20150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 945837291984273428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893165199) (lf 7231952429390097743908) (lf 13893165199) (lf 13893165199)) (lf 66528440393833)) (node (node (lf 900803497552822404) (lf 981868287690899480) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325524299813) (lf 1044957721445335096) (lf 64325524299813) (lf 64325524299813)) (node (lf 1126021967331803290) (lf 97863783120946) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105591)) (node (node (lf 10182836929063844724740) (lf 123158724870216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 1099005867393450088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 1098993765584699474) (lf 16443547845) (lf 16443547845)) (lf 3473695)) (node (node (lf 10478164982626875818004) (lf 1116998268757835840) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 747678906030800916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791) (lf 3195219))) (node (node (node (lf 1204363) (lf 1008889885857349648) (lf 1204363) (lf 1204363)) (node (lf 164933992415268) (lf 1004411579561197604) (lf 164933992415268) (lf 164933992415268)) (node (lf 12470512451469747699730) (lf 891802892347424804) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056315)) (node (node (lf 13624369291) (lf 9297969746852769595420) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296204436) (lf 14966161468) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 794719) (lf 882806688208945208) (lf 794719) (lf 794719)) (lf 8658067521)) (node (node (lf 5838659591) (lf 123159664394326) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860061) (lf 7305649318299359805448) (lf 68723570860061) (lf 68723570860061)) (lf 15503777959) (lf 3522861)) (node (node (lf 1564833) (lf 981897974504865868) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 828743699323617300) (lf 13490512069) (lf 13490512069)) (lf 7852679219) (lf 3293533))) (node (node (node (lf 1351813) (lf 1117002666804314128) (lf 1351813) (lf 1351813)) (node (lf 1966272) (lf 1004411579695415334) (lf 1966272) (lf 1966272)) (node (lf 47834326425623) (lf 7231952430489609371686) (lf 47834326425623) (lf 47834326425623)) (lf 16846119099)) (node (node (lf 11745222795) (lf 12080218164) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 1004413780866187334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 1044943972181000252) (lf 942181) (lf 942181)) (lf 3187075)) (node (node (lf 10330428900450345598984) (lf 8855337970971087274030) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 828737102253850632) (lf 1564847) (lf 1564847)) (lf 1117024664621449416) (lf 3506491)) (node (node (lf 6509830169) (lf 14966030399) (lf 6509830169) (lf 6509830169)) (node (lf 15638012041) (lf 882786898073387028) (lf 15638012041) (lf 15638012041)) (lf 68727597867123) (lf 3309929))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286643) (lf 93465736896554) (lf 33538930286643) (lf 33538930286643)) (node (lf 1843353) (lf 8560172049193664806954) (lf 1843353) (lf 1843353)) (lf 140754468946164)) (node (node (lf 5570453523) (lf 123157785346106) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719541) (lf 1098989367538212938) (lf 106115288719541) (lf 106115288719541)) (node (lf 1597603) (lf 134148204101692) (lf 1597603) (lf 1597603)) (lf 3522833)) (node (node (lf 3959660571) (lf 8043708256622689763380) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 891787500258377736) (lf 1613893) (lf 1613893)) (lf 8389533805) (lf 3227975)) (node (node (lf 1466531) (lf 74774039224328) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 9003056024455457079316) (lf 59928551710789) (lf 59928551710789)) (lf 16980549813) (lf 3309941)))) (node (node (node (node (lf 548869) (lf 12080930868) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1044957719029415956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079631) (lf 882795691481989156) (lf 16175079631) (lf 16175079631)) (lf 13872528070710259515448)) (node (node (lf 109961364447364) (lf 8855364980474223640600) (lf 109961364447364) (lf 109961364447364)) (node (lf 101716973740181) (lf 122608700391484) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605901) (lf 882803390747803698) (lf 68725718605901) (lf 68725718605901)) (lf 2056439)) (node (node (lf 99516339626131) (lf 13825065036) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260044443) (lf 6567707497755597504520) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 134148204101724) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 87971467575444) (lf 9298276011418640646208) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486466157489772093634) (lf 6567806583544469602324) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1974385) (lf 3359063))) (node (node (node (lf 1089541) (lf 622608) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 90166329573412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 909817291930681380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615675)) (node (node (lf 1130628) (lf 1116978477548535836) (lf 1130628) (lf 1130628)) (node (lf 93696104730989123407855638) (lf 1004411581708681284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 909828285973217336) (lf 1843423) (lf 1843423)) (lf 8657969249)) (node (node (lf 12282175639) (lf 123159932829786) (lf 12282175639) (lf 12282175639)) (node (lf 4362575901) (lf 747672308961034248) (lf 4362575901) (lf 4362575901)) (lf 66527500755017) (lf 3506479)) (node (node (lf 1564827) (lf 1135026961187029068) (lf 1564827) (lf 1564827)) (node (lf 1646791) (lf 882786895388966932) (lf 1646791) (lf 1646791)) (lf 7718199347) (lf 3440993))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406334308386) (lf 91265841201190) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248573974) (lf 91266713354278) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727732084797)) (node (node (lf 13892968591) (lf 123157382692916) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 122608834805830) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 1044946171204288572) (lf 843811) (lf 843811)) (lf 3293443)) (node (node (lf 10268893321) (lf 7084387492795500675124) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705568800) (lf 882780298319200264) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7315742763) (lf 3473729)) (node (node (lf 10805813401) (lf 1004392885984198664) (lf 10805813401) (lf 10805813401)) (node (lf 58829979623499) (lf 891794097328144404) (lf 58829979623499) (lf 58829979623499)) (lf 13724936103172250681444) (lf 3211631))) (node (node (node (lf 13356032135) (lf 7379508360984463310872) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834773) (lf 122607492628530) (lf 33538661834773) (lf 33538661834773)) (node (lf 1117015867253129368) (lf 891806191956049962) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980590836)) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1044950569250971730) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 945863680062013508) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 6107389979) (lf 8265123228703135580212) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1098953083654471688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211051) (lf 3424585)) (node (node (lf 98967120789636) (lf 747678908379611156) (lf 98967120789636) (lf 98967120789636)) (node (lf 1495245658989871172) (lf 747687705345048612) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 8121147479) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 747687704472633380) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16107962574) (lf 1044925280483246116) (lf 16107962574) (lf 16107962574)) (lf 136905775554745)) (node (node (lf 5033385995) (lf 9298275989428408090648) (lf 5033385995) (lf 5033385995)) (node (lf 134702322573461) (lf 115455096930364) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555702301) (lf 1098976173398655026) (lf 53332555702301) (lf 53332555702301)) (lf 2023663)) (node (node (lf 10537345173) (lf 16107044940) (lf 10537345173) (lf 10537345173)) (node (lf 1126004372998013082) (lf 666607517815701512) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047274535) (lf 3326245)) (node (node (lf 221199) (lf 1135017065582264392) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 765693306687799316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657395039200723052) (lf 3359067))) (node (node (node (lf 2483200005) (lf 15033171984) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 90167202013220) (lf 11745419407) (lf 11745419407)) (node (lf 16443400341) (lf 1044925280483508260) (lf 16443400341) (lf 16443400341)) (lf 16980599027)) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1004418178778546244) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1044936275868319800) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 7896026202252887867526) (lf 131956428636256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 7305676339897124077576) (lf 8389107741) (lf 8389107741)) (lf 13282160193960349040712) (lf 3326259)) (node (node (lf 1826967) (lf 8265105228598277226574) (lf 1826967) (lf 1826967)) (node (lf 13490512009) (lf 81370034962452) (lf 13490512009) (lf 13490512009)) (lf 16443662515) (lf 3539297))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (node (lf 100617462112403) (lf 122606687453222) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430036119) (lf 828755793951522858) (lf 14430036119) (lf 14430036119)) (lf 68727329366077)) (node (node (lf 149535729000462) (lf 105565330604086) (lf 149535729000462) (lf 149535729000462)) (node (lf 35737953558553) (lf 1098987168514957382) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1044950569250865212) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 101715094446217) (lf 9298023803242437673012) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 74772965195784) (lf 565315) (lf 565315)) (lf 16040943787) (lf 3178821)) (node (node (lf 15101075617) (lf 882780300131205128) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233316286277107722) (lf 909808495837659156) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13724936101522781798452) (lf 3457393))) (node (node (node (lf 40133852209159) (lf 7379535382582227583000) (lf 40133852209159) (lf 40133852209159)) (node (lf 64324987412501) (lf 1004410481391730744) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 1044928579018391594) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056879)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (node (lf 864792845495992472) (lf 127550328922204) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315693637) (lf 1044942872938086468) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 14698127515) (lf 8043708257722201391158) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 6567779561946705330196) (lf 1630279) (lf 1630279)) (lf 7449960527) (lf 3293515)) (node (node (lf 1026919682161262724) (lf 828743701672427540) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 765702102780821540) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 1080973869248479299) (lf 1597573) (lf 1597573)) (node (lf 7315365931) (lf 122606552842276) (lf 7315365931) (lf 7315365931)) (node (lf 63228026216531) (lf 7453367401470543560740) (lf 63228026216531) (lf 63228026216531)) (lf 16712114361)) (node (node (lf 1400971) (lf 136349911810076) (lf 1400971) (lf 1400971)) (node (lf 828761849185206420) (lf 14966030396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12839366271999406604316) (lf 1044936275599523896) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 9445859000902036996286)) (node (node (lf 6641530511650192507012) (lf 123159127523406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124085) (lf 6272631650169745866760) (lf 4094124085) (lf 4094124085)) (lf 16040911047) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 8855419050058031251528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 7231925398996240449556) (lf 57729259986953) (lf 57729259986953)) (lf 1974505) (lf 3178845))) (node (node (node (lf 10000343173) (lf 1008911876090232848) (lf 10000343173) (lf 10000343173)) (node (lf 16174817455) (lf 1004403883113906214) (lf 16174817455) (lf 16174817455)) (node (lf 16443285653) (lf 1098968476817391652) (lf 16443285653) (lf 16443285653)) (lf 16846315739)) (node (node (lf 5301739535) (lf 100067638165556) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669463) (lf 1044957722250641476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585337444088922144) (lf 107758314094652) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17248952545)) (node (node (lf 18143619751945) (lf 138554572243056) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 765686710691774472) (lf 516143) (lf 516143)) (lf 9150666052579048063176) (lf 3211577)) (node (node (lf 4362346525) (lf 9298276025712291807322) (lf 4362346525) (lf 4362346525)) (node (lf 13490495625) (lf 7305793440084505690132) (lf 13490495625) (lf 13490495625)) (lf 16846315699) (lf 3309923))) (node (node (node (lf 9597689991) (lf 119856968712216) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 882798991828877354) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040023) (lf 1044928579018129450) (lf 2040023) (lf 2040023)) (lf 114852675792889672658419772)) (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 122609103241290) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 7248511036) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 10805780617) (lf 9298059832039456702516) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 7453367386077380771848) (lf 1614019) (lf 1614019)) (lf 1126030764498567338) (lf 3293509)) (node (node (lf 417827) (lf 74773166784520) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 1044916484390486036) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980582645) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 8855301930079440338968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 1004413779926663224) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407790235) (lf 828760191998033970) (lf 138003407790235) (lf 138003407790235)) (lf 974959)) (node (node (lf 1220629) (lf 13422395464) (lf 1220629) (lf 1220629)) (node (lf 1116998273120764056) (lf 134155384815708) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6778560549) (lf 1044943972449714246) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 1286173) (lf 1116994970222952506) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 738671708923527188) (lf 47834057990151) (lf 47834057990151)) (lf 16175194343) (lf 3408207)) (node (node (lf 100617059360903) (lf 891794096455729172) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 801730899799851044) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577781943) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 81370236551188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 7305739405685070168100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 70926621122665)) (node (node (lf 109960357789828) (lf 1080947480969445400) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524299797) (lf 101162318291000) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555817037) (lf 1098976173398392882) (lf 53332555817037) (lf 53332555817037)) (lf 2105583)) (node (node (lf 10182836931262867980292) (lf 131954818023496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 134148204101727) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547813) (lf 1044950569519480914) (lf 16443547813) (lf 16443547813)) (lf 3490079)) (node (node (lf 10478164998020239958042) (lf 1135012667535753280) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768159698950) (lf 747678908178284564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911055) (lf 3227987))) (node (node (node (lf 1335435) (lf 12080021520) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 909817291058266148) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 8560181053094384680996) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615731)) (node (node (lf 13624500363) (lf 7379562406379015110684) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 134148203995196) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 8560172056890246201400) (lf 778331) (lf 778331)) (lf 8658034801)) (node (node (lf 5838921751) (lf 131955757547606) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 7453223270889304653832) (lf 4362575925) (lf 4362575925)) (lf 9076870068535266164902) (lf 3359023)) (node (node (lf 1826977) (lf 981902372551442508) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 828743701471100948) (lf 13490512069) (lf 13490512069)) (lf 7986896979) (lf 3318163))) (node (node (node (lf 1613957) (lf 131948912148496) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 1004413778718703654) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 828753597075750950) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9298289549712696230074)) (node (node (lf 13892706443) (lf 113261777895476) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 945864779774967878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 1098987168514752572) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 84122774184073) (lf 9150485876150976970798) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 7231952413996934955016) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 3522875)) (node (node (lf 4362346513) (lf 127558314950719) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 9002893894868871446548) (lf 1663051) (lf 1663051)) (lf 66528306159669) (lf 3342697))) (node (node (node (lf 13355835527) (lf 7379481339386699038744) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 122607492366386) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040009) (lf 882798992701292586) (lf 2040009) (lf 2040009)) (lf 140754468946164)) (node (node (lf 82814444134824463330082835) (lf 131953878499386) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974297) (lf 1099000918181838922) (lf 101717107974297) (lf 101717107974297)) (node (lf 8929278100447367282850) (lf 7453376426261984362564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522835)) (node (node (lf 6107144219) (lf 8265069185507607035956) (lf 6107144219) (lf 6107144219)) (node (lf 42336097181701) (lf 909801898767892488) (lf 42336097181701) (lf 42336097181701)) (lf 7584194637) (lf 3260743)) (node (node (lf 1351717) (lf 1098953083654496264) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 1098959680724369428) (lf 59929625469003) (lf 59929625469003)) (lf 16443547829) (lf 3342709)))) (node (node (node (node (lf 155655) (lf 12080144436) (lf 155655) (lf 155655)) (node (lf 837765199679471754) (lf 81371108990996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079625) (lf 909817289648865316) (lf 16175079625) (lf 16175079625)) (lf 13872496543863466164280)) (node (node (lf 1138699) (lf 8855419023669752184856) (lf 1138699) (lf 1138699)) (node (lf 134702591025331) (lf 108858027065404) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398229021) (lf 909824987438334002) (lf 51133398229021) (lf 51133398229021)) (lf 2056431)) (node (node (lf 10537312403) (lf 14362001484) (lf 10537312403) (lf 10537312403)) (node (lf 855786745484361882) (lf 666607515668217864) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449944167) (lf 1099005860212736104) (lf 7449944167) (lf 7449944167)) (lf 3227941)) (node (node (lf 270351) (lf 963880277192048712) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 6789167512429386874900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129856946281) (lf 3424599))) (node (node (node (lf 1409359877) (lf 13825064976) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 122606553104420) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 9002920925262728740900) (lf 1728709) (lf 1728709)) (lf 8255332411)) (node (node (lf 1278090) (lf 1134992876326453276) (lf 1278090) (lf 1278090)) (node (lf 93696104730989123407757334) (lf 909834883244310596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 909828287046959160) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 12282159251) (lf 131956025983066) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 7231871349203642138632) (lf 8389140541) (lf 8389140541)) (lf 66528037642341) (lf 3162419)) (node (node (lf 1826971) (lf 1117015860944044108) (lf 1826971) (lf 1826971)) (node (lf 15638012103) (lf 891794094777925652) (lf 15638012103) (lf 15638012103)) (lf 111830139851395719213236274) (lf 3473761))) (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 122606687322150) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038389123694614) (lf 882796792604295206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 70926889558125)) (node (node (lf 927837190347636870) (lf 131953475846196) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737953558581) (lf 1044943972181205062) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 111057922768956) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 12416393367) (lf 9297996781644673400884) (lf 12416393367) (lf 12416393367)) (node (lf 12953526433) (lf 891787497708158984) (lf 12953526433) (lf 12953526433)) (lf 7449960491) (lf 3506497)) (node (node (lf 12953329821) (lf 747672311309844488) (lf 12953329821) (lf 12953329821)) (node (lf 50032947060747) (lf 9002902902068126203924) (lf 50032947060747) (lf 50032947060747)) (lf 112434676557187077582389300) (lf 3285391))) (node (node (node (lf 1122313) (lf 810731500911099928) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 1044957721042681906) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 909820590465564714) (lf 1794139) (lf 1794139)) (lf 17181942004)) (node (node (lf 14161191059) (lf 12885524544) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703129) (lf 1044957723190165586) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258181) (lf 1044942872669552708) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 10537361555) (lf 9298140896832749518900) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1044909887589253128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584211047) (lf 3162443)) (node (node (lf 125356406513826) (lf 1004393986301149204) (lf 125356406513826) (lf 125356406513826)) (node (lf 1495254455082893380) (lf 6789167521225479897124) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 8121147447) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 16643981347) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1004393987374891044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406408) (lf 90167201726500) (lf 131956429406408) (lf 131956429406408)) (lf 16712130745)) (node (node (lf 5033517067) (lf 109961632350236) (lf 5033517067) (lf 5033517067)) (node (lf 101716973625493) (lf 122609640030268) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 1098976173398786098) (lf 68725987057693) (lf 68725987057693)) (lf 2023647)) (node (node (lf 12147957909) (lf 16643981388) (lf 12147957909) (lf 12147957909)) (node (lf 4362575931) (lf 8559955857719852957704) (lf 4362575931) (lf 4362575931)) (lf 6912794663) (lf 3162407)) (node (node (lf 188431) (lf 8043744296414825070664) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 765693307761541140) (lf 1646665) (lf 1646665)) (lf 1657395039200723048) (lf 3391835))) (node (node (node (lf 4630683653) (lf 16107044880) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1098968476817285156) (lf 16040452263) (lf 16040452263)) (node (lf 2007237) (lf 90167201988644) (lf 2007237) (lf 2007237)) (lf 16980599019)) (node (node (lf 1140973579) (lf 109962840309806) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669491) (lf 107758515617860) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348640) (lf 891820483057057852) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17249050817)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 7453250292487068925960) (lf 532543) (lf 532543)) (lf 13282196222757368004680) (lf 3424567)) (node (node (lf 8191210140627507527822) (lf 8265123242996786741326) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646789) (lf 1044916484390223892) (lf 1646789) (lf 1646789)) (lf 16577880275) (lf 3162467))) (node (node (node (lf 2617368583) (lf 10201169944) (lf 2617368583) (lf 2617368583)) (node (lf 133602945179827) (lf 1098969576328912934) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 828755797172748330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329235005)) (node (node (lf 1224996691971784712) (lf 109963377180726) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 1099000917913403462) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 115455969345596) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 10268876937) (lf 8043681235024925491252) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 1044909887320457224) (lf 581699) (lf 581699)) (lf 16846250187) (lf 3195205)) (node (node (lf 303139) (lf 1004410478170505224) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 9002920916466635718676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13724936103172250566708) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 8855274908481676066840) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538930286629) (lf 891813887665029176) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 93465736871978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056863)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 127558314950748) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315693605) (lf 9003056050843736145988) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 14698111123) (lf 9298276005921082507318) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 6789140490831622602772) (lf 47834058006599) (lf 47834058006599)) (lf 7449731119) (lf 3342667)) (node (node (lf 10846928735012479320070) (lf 105013293056020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028197556295) (lf 8560054952304818077732) (lf 61028197556295) (lf 61028197556295)) (lf 16712130775) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 10200743952) (lf 1138823) (lf 1138823)) (node (lf 7315365925) (lf 882795693293994020) (lf 7315365925) (lf 7315365925)) (node (lf 63228026183699) (lf 882795693092667428) (lf 63228026183699) (lf 63228026183699)) (lf 17249018041)) (node (node (lf 1663115) (lf 138548935098396) (lf 1663115) (lf 1663115)) (node (lf 1098979476296319140) (lf 127558314950716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861148) (lf 101162318004280) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067577)) (node (node (lf 1237015) (lf 136353267253326) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 6789140484234552836104) (lf 68723570860085) (lf 68723570860085)) (lf 16040911015) (lf 3326251)) (node (node (lf 1319067) (lf 9150593976835685220424) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 8560090972305744085012) (lf 57729259970569) (lf 57729259970569)) (lf 2105585) (lf 3195229))) (node (node (node (lf 11074084997) (lf 109956263641104) (lf 11074084997) (lf 11074084997)) (node (lf 1573038) (lf 122606687060006) (lf 1573038) (lf 1573038)) (node (lf 134154513055892) (lf 765703200144965670) (lf 134154513055892) (lf 134154513055892)) (lf 16846315707)) (node (node (lf 5301723147) (lf 102266661453876) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 107759388057668) (lf 100617327796375) (lf 100617327796375)) (node (lf 2105569) (lf 1044942872669356092) (lf 2105569) (lf 2105569)) (lf 17248952513)) (node (node (lf 31338296188949) (lf 138555109113976) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581247) (lf 9002776794681489833992) (lf 1581247) (lf 1581247)) (lf 1080992019110461640) (lf 3359035)) (node (node (lf 6509830173) (lf 9298276029010826690656) (lf 6509830173) (lf 6509830173)) (node (lf 1908937) (lf 7453367392674450538516) (lf 1908937) (lf 1908937)) (lf 16309182643) (lf 3178857))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (node (lf 8929061900174174208146) (lf 1004411579963850794) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761433) (lf 93465736609834) (lf 1761433) (lf 1761433)) (lf 114852675792889672121417788)) (node (node (lf 5570207763) (lf 136351656640566) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1044957722653294666) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 134148203970620) (lf 1990887) (lf 1990887)) (lf 3440913)) (node (node (lf 12416393353) (lf 981883680853688372) (lf 12416393353) (lf 12416393353)) (node (lf 1630403) (lf 8560172030501967134728) (lf 1630403) (lf 1630403)) (lf 7584194667) (lf 3342661)) (node (node (lf 1351843) (lf 122604674056200) (lf 1351843) (lf 1351843)) (node (lf 1053962173196812426) (lf 81371108966420) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 136905641205941) (lf 3178869))) (node (node (node (lf 9740205143286557491204) (lf 7896107267041817853976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864357) (lf 1004418177973239864) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967331868874) (lf 882803388063383602) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 909407)) (node (node (lf 29139004497941) (lf 113263120072776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 127550597431391) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 8560235117180634153034) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 51129237069845) (lf 1135009369000869946) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217821735768226848834) (lf 8560027921910960783380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194319) (lf 3440975)) (node (node (lf 127005875364007) (lf 1004411578487455764) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 8560090981101837107236) (lf 13893198023) (lf 13893198023)) (lf 16577650871) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 122605479362580) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 828752498637864996) (lf 15101190345) (lf 15101190345)) (lf 66528306077753)) (node (node (lf 900803497552822404) (lf 1116976278525280280) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987297813) (lf 122607895412792) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 7453367409167124955186) (lf 68725987057755) (lf 68725987057755)) (lf 2105567)) (node (node (lf 10182836931263069331460) (lf 136352864600136) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001260109995) (lf 134155384815724) (lf 138001260109995) (lf 138001260109995)) (node (lf 15369543845) (lf 1098993765584830546) (lf 15369543845) (lf 15369543845)) (lf 3522847)) (node (node (lf 10537361557) (lf 9298140903429819285568) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 747678909252026388) (lf 127008023109831) (lf 127008023109831)) (lf 16040911023) (lf 3277139))) (node (node (node (lf 1597579) (lf 12885426192) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 945846088077295652) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 909817290856939556) (lf 14698602707) (lf 14698602707)) (lf 8389615723)) (node (node (lf 10470113412) (lf 8855337961075482624028) (lf 10470113412) (lf 10470113412)) (node (lf 31339772796967) (lf 134155384815676) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 882806689282687032) (lf 778327) (lf 778327)) (lf 8658034785)) (node (node (lf 10268893331) (lf 136353804124246) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 8560027915313891016712) (lf 35738221977629) (lf 35738221977629)) (lf 1908841) (lf 3408175)) (node (node (lf 1269911) (lf 1008926169741606988) (lf 1269911) (lf 1269911)) (node (lf 128106595147973) (lf 828743702544842772) (lf 128106595147973) (lf 128106595147973)) (lf 8255332435) (lf 3375457))) (node (node (node (lf 11074183301) (lf 136347495530512) (lf 11074183301) (lf 11074183301)) (node (lf 63225610018867) (lf 945847187588923430) (lf 63225610018867) (lf 63225610018867)) (node (lf 12617996332616565440534) (lf 882796790993616934) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2072701)) (node (node (lf 11745222791) (lf 117659824472116) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1004418178912763974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 945866977925742652) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 10268893333) (lf 963865983540887598) (lf 10268893333) (lf 10268893333)) (node (lf 96718788228421268288241696) (lf 828737104401334280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7449976939) (lf 3350935)) (node (node (lf 6509830161) (lf 666607518017028104) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 891794096254402580) (lf 50033081294923) (lf 50033081294923)) (lf 68727597867109) (lf 3178861))) (node (node (node (lf 11208417415) (lf 783709903146827800) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 1004411580500721714) (lf 31339638579221) (lf 31339638579221)) (node (lf 1646745) (lf 9002893906963499352106) (lf 1646745) (lf 1646745)) (lf 140754468946164)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 115455097012306) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 891820485607211076) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 3959644179) (lf 8855364995867386429492) (lf 3959644179) (lf 3959644179)) (node (lf 11953940561512800755778) (lf 945830695786921992) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 8389501005) (lf 3293511)) (node (node (lf 3557072901) (lf 738671709124853780) (lf 3557072901) (lf 3557072901)) (node (lf 59929625468997) (lf 6272640672762163413028) (lf 59929625468997) (lf 59929625468997)) (lf 9298276040563618513076) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 13422362659) (lf 155659) (lf 155659)) (node (lf 1053944579064422562) (lf 122605479493652) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15034073288) (lf 945846087204700196) (lf 15034073288) (lf 15034073288)) (lf 13872528070710259417144)) (node (node (lf 2885804043) (lf 8855446045267516456984) (lf 2885804043) (lf 2885804043)) (node (lf 99517816152213) (lf 122608834625596) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718605853) (lf 909824988512075826) (lf 68725718605853) (lf 68725718605853)) (lf 2056415)) (node (node (lf 86321931657349) (lf 14630469708) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126004372998078634) (lf 7231790284410349322248) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7986815079) (lf 3260709)) (node (node (lf 778273) (lf 981894675969966152) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 765693304540315668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 70926084186217) (lf 3490135))) (node (node (node (lf 2483101701) (lf 14362001424) (lf 2483101701) (lf 2483101701)) (node (lf 11745452175) (lf 1044925280483532836) (lf 11745452175) (lf 11745452175)) (node (lf 2007251) (lf 945846087875969060) (lf 2007251) (lf 2007251)) (lf 8255266907)) (node (node (lf 10470113412) (lf 9298140883638609985564) (lf 10470113412) (lf 10470113412)) (node (lf 93696104730988573316399126) (lf 1004413780731969604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 1044936275599786040) (lf 1827031) (lf 1827031)) (lf 8657838145)) (node (node (lf 12282159239) (lf 136354072559706) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 765686707470549000) (lf 4094074909) (lf 4094074909)) (lf 66527500738633) (lf 3277107)) (node (node (lf 1237135) (lf 1135030259721961548) (lf 1237135) (lf 1237135)) (node (lf 13490512009) (lf 909808493555843092) (lf 13490512009) (lf 13490512009)) (lf 16577896691) (lf 3490145))) (node (node (node (lf 1543577607) (lf 102264782405656) (lf 1543577607) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 1044926379995160614) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134471) (lf 945847188461338662) (lf 14430134471) (lf 14430134471)) (lf 70926889492573)) (node (node (lf 1224996691971784712) (lf 136351522422836) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772813337) (lf 1044957722384859206) (lf 31339772813337) (lf 31339772813337)) (node (lf 942115) (lf 1098989367538040892) (lf 942115) (lf 942115)) (lf 3326211)) (node (node (lf 88520954912905) (lf 7379562419573154644020) (lf 88520954912905) (lf 88520954912905)) (node (lf 17248559289) (lf 909801896486076424) (lf 17248559289) (lf 17248559289)) (lf 7181262891) (lf 3522881)) (node (node (lf 15100813469) (lf 1004393985495842824) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 909808494763917332) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 13724936103172250681396) (lf 3408241))) (node (node (node (lf 13745036271623) (lf 8855247886883911794712) (lf 13745036271623) (lf 13745036271623)) (node (lf 29140480991253) (lf 122607895019576) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 9002920928561263624234) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 12013723795) (lf 113262583201856) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 115455969452114) (lf 136902151184565) (lf 136902151184565)) (node (lf 7047258149) (lf 107759388033092) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 10537361547) (lf 9298167918430513791028) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 1098953083654602760) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584211023) (lf 3244363)) (node (node (lf 125355399856260) (lf 860280997248581652) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254456089550922) (lf 7231889378995314442276) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 7986667575) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 16643981379) (lf 1204357) (lf 1204357)) (node (lf 4093992997) (lf 1004400584444756004) (lf 4093992997) (lf 4093992997)) (node (lf 16107962568) (lf 1098968476816998436) (lf 16107962568) (lf 16107962568)) (lf 141303956283577)) (node (node (lf 1171595) (lf 10469605404) (lf 1171595) (lf 1171595)) (node (lf 134702591025317) (lf 6174531644) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718491165) (lf 882806686598266936) (lf 68725718491165) (lf 68725718491165)) (lf 2023615)) (node (node (lf 99516339626117) (lf 16912449612) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 666607518889443336) (lf 35738222026781) (lf 35738222026781)) (lf 15638257863) (lf 3309863)) (node (node (lf 516119) (lf 8855401035659521736776) (lf 516119) (lf 516119)) (node (lf 57729259987013) (lf 9002776801278559600660) (lf 57729259987013) (lf 57729259987013)) (lf 1657395039200706664) (lf 3440987))) (node (node (node (lf 4630814725) (lf 16643981328) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1004396186532397094) (lf 131403384971407) (lf 131403384971407)) (node (lf 1613973) (lf 1098968476817260580) (lf 1613973) (lf 1613973)) (lf 16980599003)) (node (node (lf 1140973575) (lf 123156980039726) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 122608700588100) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 909834881834975292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018097)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 765686709618032648) (lf 516155) (lf 516155)) (lf 13282196226605860044872) (lf 3473719)) (node (node (lf 2214830105) (lf 8265123247394833252438) (lf 2214830105) (lf 2214830105)) (node (lf 15638012101) (lf 81371108704276) (lf 15638012101) (lf 15638012101)) (lf 16577880243) (lf 3195235))) (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (node (lf 6863008549520194945170) (lf 1099000915765919782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843415) (lf 882798990016872490) (lf 1843415) (lf 1843415)) (lf 68726792364093)) (node (node (lf 149535729000456) (lf 119858981978166) (lf 149535729000456) (lf 149535729000456)) (node (lf 66524279136281) (lf 945866978798223434) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1098993765584617532) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 12416393365) (lf 8265042163909842763828) (lf 12416393365) (lf 12416393365)) (node (lf 614467) (lf 74774038937608) (lf 614467) (lf 614467)) (lf 16846250155) (lf 3227973)) (node (node (lf 319523) (lf 1004411577682149384) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 945837292856688660) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 136905641320629) (lf 3506545))) (node (node (node (lf 40133315338245) (lf 864774696439644184) (lf 40133315338245) (lf 40133315338245)) (node (lf 33538930286613) (lf 1004411580903374904) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855819) (lf 1098971775352143914) (lf 138003407855819) (lf 138003407855819)) (lf 1007735)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (node (lf 1116994424628740248) (lf 7248535644) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7852564549) (lf 1098986069003436100) (lf 7852564549) (lf 7852564549)) (lf 3391773)) (node (node (lf 14698111115) (lf 864793388137316410) (lf 14698111115) (lf 14698111115)) (node (lf 56630687899719) (lf 738671706776043540) (lf 56630687899719) (lf 56630687899719)) (lf 110620845065368920025317422) (lf 3391821)) (node (node (lf 10847144907794593103878) (lf 122605479100436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 6789203550022498926628) (lf 43435743043599) (lf 43435743043599)) (lf 16712130743) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 864774695634010128) (lf 1204359) (lf 1204359)) (node (lf 164933992267812) (lf 1004410480049553444) (lf 164933992267812) (lf 164933992267812)) (node (lf 12470512453668972421186) (lf 8560172045895129923620) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16712016057)) (node (node (lf 11476787339) (lf 810733699934355484) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319124) (lf 7248273468) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492372788972978204) (lf 1098979471933276216) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8658067569)) (node (node (lf 3691192343) (lf 138552290541646) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 738665109706276872) (lf 4094124061) (lf 4094124061)) (lf 16577781959) (lf 3391789)) (node (node (lf 1319063) (lf 9150666034429723279432) (lf 1319063) (lf 1319063)) (node (lf 1477237857281687620) (lf 801722104780570644) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 1990771) (lf 3244381))) (node (node (node (lf 13221568645) (lf 963880277192015888) (lf 13221568645) (lf 13221568645)) (node (lf 1966254) (lf 882796792805621798) (lf 1966254) (lf 1966254)) (node (lf 1761367) (lf 765703203366191142) (lf 1761367) (lf 1761367)) (lf 16846250203)) (node (node (lf 5301723143) (lf 105565196386356) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 122608700719172) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843361) (lf 107759387836476) (lf 1843361) (lf 1843361)) (lf 17248821441)) (node (node (lf 31337759285257) (lf 7600959373956556062766) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 801715504489578504) (lf 1564859) (lf 1564859)) (lf 1117020816129425608) (lf 3391803)) (node (node (lf 2214797329) (lf 122606687084582) (lf 2214797329) (lf 2214797329)) (node (lf 1646729) (lf 882786896999645204) (lf 1646729) (lf 1646729)) (lf 9224480056519836713138) (lf 3211625))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 945849386612178986) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843401) (lf 1098971775351881770) (lf 1843401) (lf 1843401)) (lf 114852565098911132447113276)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023577) (lf 111057922941002) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 127550597431356) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 6789122479188201341064) (lf 1008905279020564532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663171) (lf 882780301003620360) (lf 1663171) (lf 1663171)) (lf 68726792478797) (lf 3162439)) (node (node (lf 1368227) (lf 1044909887320743944) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 1098959680724238356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712114357) (lf 3195253))) (node (node (node (lf 9740205143287027277828) (lf 8855337958876459368472) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64325255864341) (lf 122607895281720) (lf 64325255864341) (lf 64325255864341)) (node (lf 999919527894007962) (lf 97862709379122) (lf 999919527894007962) (lf 999919527894007962)) (lf 115457138689183988937637950)) (node (node (lf 10182728842672787832836) (lf 117661166649416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 127558314983528) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 1044946171204436042) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 51129505521685) (lf 8855337980866691924032) (lf 51129505521685) (lf 51129505521685)) (node (lf 98530627489893313900199942) (lf 738671709997269012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194287) (lf 3490127)) (node (node (lf 819750800901554310) (lf 909808494965243924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 9002812838871671652388) (lf 16040714443) (lf 16040714443)) (lf 9150697582724241866934) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 12080021539) (lf 286725) (lf 286725)) (node (lf 3959808043) (lf 1044916484390510612) (lf 3959808043) (lf 3959808043)) (node (lf 16174932169) (lf 9002839860469435924516) (lf 16174932169) (lf 16174932169)) (lf 13872528070710259515496)) (node (node (lf 109961364447366) (lf 1134990677303197720) (lf 109961364447366) (lf 109961364447366)) (node (lf 101716973740197) (lf 107758515421244) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555816989) (lf 882803389674061874) (lf 53332555816989) (lf 53332555816989)) (lf 2105535)) (node (node (lf 86321931657363) (lf 138551887888456) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109979) (lf 6272559592575707807752) (lf 138001260109979) (lf 138001260109979)) (node (lf 1099005867796758692) (lf 127550597431388) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178789)) (node (node (lf 10805813397) (lf 9298167925027583557696) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 9002758786880050085908) (lf 118211393151111) (lf 118211393151111)) (lf 16040714415) (lf 3342675))) (node (node (node (lf 7158066364012550996100) (lf 13422362640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 1004418176631062564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 8560199067492894195748) (lf 16309248211) (lf 16309248211)) (lf 8389615707)) (node (node (lf 10470113412) (lf 9298059818845317169180) (lf 10470113412) (lf 10470113412)) (node (lf 93696104730989123407855654) (lf 891820484734795844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 891813888537444408) (lf 778319) (lf 778319)) (lf 8658034753)) (node (node (lf 10268893319) (lf 138552827412566) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 738665112927502344) (lf 68723839311925) (lf 68723839311925)) (lf 66528037642343) (lf 3457327)) (node (node (lf 1269903) (lf 1117012562409111628) (lf 1269903) (lf 1269903)) (node (lf 110514274869385) (lf 9002839851673342902292) (lf 110514274869385) (lf 110514274869385)) (lf 8255332403) (lf 3408225))) (node (node (node (lf 13221798021) (lf 8855139800492854706200) (lf 13221798021) (lf 13221798021)) (node (lf 63225878437907) (lf 1004418176765280294) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672278) (lf 1044926379994873894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727732084845)) (node (node (lf 13892706439) (lf 119858847760436) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 108858027245638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 111056849027132) (lf 843843) (lf 843843)) (lf 3285391)) (node (node (lf 101715094462601) (lf 1116988373153185838) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806492703664705601568) (lf 828737105475076104) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7315742795) (lf 3440961)) (node (node (lf 6510092321) (lf 738665112055087112) (lf 6510092321) (lf 6510092321)) (node (lf 43435877294091) (lf 8560181044298291658772) (lf 43435877294091) (lf 43435877294091)) (lf 68727597867061) (lf 3244397))) (node (node (node (lf 13355901063) (lf 8855220865286147522584) (lf 13355901063) (lf 13355901063)) (node (lf 33538661834789) (lf 1004418177570586674) (lf 33538661834789) (lf 33538661834789)) (node (lf 2039961) (lf 8560181056392919564330) (lf 2039961) (lf 2039961)) (lf 17181942010)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 122609640112210) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315726437) (lf 8560199085085080240196) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 6107127819) (lf 8855401024664405458996) (lf 6107127819) (lf 6107127819)) (node (lf 11953832472922519257092) (lf 74774039199752) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 110016824881924623630630988) (lf 3342663)) (node (node (lf 10773348927598900822020) (lf 1004392886789505044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124504285601153092) (lf 747687702123823140) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023543) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 1099000914557960212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16107815112) (lf 90166127984676) (lf 16107815112) (lf 16107815112)) (lf 13872528070710125199416)) (node (node (lf 5033287691) (lf 9298239960631389061144) (lf 5033287691) (lf 5033287691)) (node (lf 134702322573477) (lf 122609103093820) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725987057741) (lf 97863783383090) (lf 68725987057741) (lf 68725987057741)) (lf 2056383)) (node (node (lf 99516339658901) (lf 15033172044) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 7305577260705321746440) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7047274567) (lf 3309861)) (node (node (lf 221207) (lf 1080973869248512072) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 7231889370199221420052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1657386792662171752) (lf 3539287))) (node (node (node (lf 4630585349) (lf 14630469648) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 1044957720103157796) (lf 16040452267) (lf 16040452267)) (node (lf 1728661) (lf 945846088949710884) (lf 1728661) (lf 1728661)) (lf 8255135803)) (node (node (lf 1278084) (lf 9150593952646429409308) (lf 1278084) (lf 1278084)) (node (lf 101717107957927) (lf 945863680263340100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 101162318266424) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 7231889363602151653384) (lf 8389107765) (lf 8389107765)) (lf 66528037642313) (lf 3309875)) (node (node (lf 1564823) (lf 1117024657037197388) (lf 1564823) (lf 1564823)) (node (lf 15638012103) (lf 945837291111677972) (lf 15638012103) (lf 15638012103)) (lf 16846332147) (lf 3514795))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (node (lf 102816619602099) (lf 91266713640998) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650887) (lf 9002812842170206535722) (lf 16577650887) (lf 16577650887)) (lf 68727329366109)) (node (node (lf 149534722342920) (lf 138550545711156) (lf 149534722342920) (lf 149534722342920)) (node (lf 66524279136309) (lf 108858899685446) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 115454895603772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 10805780629) (lf 864790089602433076) (lf 10805780629) (lf 10805780629)) (node (lf 1153027620231119008) (lf 945830694041911304) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040943819) (lf 3547567)) (node (node (lf 12953329817) (lf 828737104602660872) (lf 12953329817) (lf 12953329817)) (node (lf 99740291179273090748661770) (lf 8560199058696801173524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13724918087124272316468) (lf 3441009))) (node (node (node (lf 40133315338247) (lf 7379517368183718068248) (lf 40133315338247) (lf 40133315338247)) (node (lf 64324987412517) (lf 882806688410271800) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278171) (lf 945849387484594218) (lf 51133398278171) (lf 51133398278171)) (lf 1056887)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 1099000918718709842) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852630117) (lf 1098986069003305028) (lf 7852630117) (lf 7852630117)) (lf 3375385)) (node (node (lf 12550643867) (lf 7896107283534492270646) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 6272631656766815633428) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584210991) (lf 3260747)) (node (node (lf 1026919682161262724) (lf 801722103908155412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495254456089550916) (lf 7748398213060121411620) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 16712130803) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 1080973869248479267) (lf 1335429) (lf 1335429)) (node (lf 7315218469) (lf 1004403882979688484) (lf 7315218469) (lf 7315218469)) (node (lf 1728595) (lf 7305793448880598712356) (lf 1728595) (lf 1728595)) (lf 16712114409)) (node (node (lf 1269899) (lf 131951865233436) (lf 1269899) (lf 1269899)) (node (lf 134702322458773) (lf 6376095804) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861196) (lf 909828284765143096) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 1958111)) (node (node (lf 12147990677) (lf 117661569302606) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311931) (lf 9002677715489687502856) (lf 68723839311931) (lf 68723839311931)) (lf 15638257831) (lf 3326247)) (node (node (lf 778255) (lf 8265123239698251857992) (lf 778255) (lf 778255)) (node (lf 40136939708425) (lf 801722101559345172) (lf 40136939708425) (lf 40136939708425)) (lf 1974511) (lf 3539291))) (node (node (node (lf 1122437) (lf 16912449552) (lf 1122437) (lf 1122437)) (node (lf 8781505959233624260750) (lf 1004400584578973734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007189) (lf 1044925280752042020) (lf 2007189) (lf 2007189)) (lf 16980598971)) (node (node (lf 3154255887) (lf 136351119769646) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 1044942872669577284) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 945863679390810172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018049)) (node (node (lf 31337759301653) (lf 136355548954736) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 8560054936911655288840) (lf 516151) (lf 516151)) (lf 13282196226605860028488) (lf 3506487)) (node (node (lf 2214830097) (lf 9298140915524447191126) (lf 2214830097) (lf 2214830097)) (node (lf 13490495625) (lf 1098959680723976212) (lf 13490495625) (lf 13490495625)) (lf 16846315731) (lf 3260771))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273753084066) (lf 1004403883382341674) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761481) (lf 93464662868010) (lf 1761481) (lf 1761481)) (lf 114852675792889672658419804)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 111057050501194) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876131) (lf 127550328897596) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 101715631349897) (lf 8855337974269622157364) (lf 101715631349897) (lf 101715631349897)) (node (lf 680003) (lf 1098953083654209544) (lf 680003) (lf 680003)) (lf 15772246187) (lf 3260741)) (node (node (lf 352291) (lf 945830694914506760) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 9002956945263654748180) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980549875) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 8265006119719660945432) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524332597) (lf 909828286174543928) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410684874907) (lf 1044928579286925354) (lf 120410684874907) (lf 120410684874907)) (lf 1007727)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780440) (lf 14966161500) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852564517) (lf 108858899660870) (lf 7852564517) (lf 7852564517)) (lf 3473693)) (node (node (lf 14698373275) (lf 8855337977568157040698) (lf 14698373275) (lf 14698373275)) (node (lf 47833655336967) (lf 7453223277486374420500) (lf 47833655336967) (lf 47833655336967)) (lf 16175194347) (lf 3359055)) (node (node (lf 10847144912192639614982) (lf 882786897200971796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 801730897652367396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880279) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 900803493189845008) (lf 1597575) (lf 1597575)) (node (lf 164933992415274) (lf 891802892548751396) (lf 164933992415274) (lf 164933992415274)) (node (lf 12470404365078690807826) (lf 882795694166409252) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9445854497302812360888)) (node (node (lf 11476885643) (lf 8264952078723155656732) (lf 11476885643) (lf 11476885643)) (node (lf 1098977826827436180) (lf 7248535612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 7453367412465659838520) (lf 1826911) (lf 1826911)) (lf 8658067553)) (node (node (lf 5838675991) (lf 119861129461846) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 7231862342004387381256) (lf 8389107771) (lf 8389107771)) (lf 16577781927) (lf 3457325)) (node (node (lf 1319055) (lf 9298239987019668127816) (lf 1319055) (lf 1319055)) (node (lf 1477220814650114056) (lf 9002812830075578630164) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 7852679251) (lf 3277149))) (node (node (node (lf 1220741) (lf 1080973869248479248) (lf 1220741) (lf 1220741)) (node (lf 16107700398) (lf 1004410480183771174) (lf 16107700398) (lf 16107700398)) (node (lf 65426781003847) (lf 828753594928267302) (lf 65426781003847) (lf 65426781003847)) (lf 16846250171)) (node (node (lf 5301985295) (lf 109963242962996) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1098986069003329604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 1098986069003108412) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 10330428900450345598996) (lf 7896107279136445759534) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 801715507710803976) (lf 1564855) (lf 1564855)) (lf 1117024664621465800) (lf 3440955)) (node (node (lf 4362346521) (lf 122608834625599) (lf 4362346521) (lf 4362346521)) (node (lf 15638012041) (lf 8560172037099036901396) (lf 15638012041) (lf 15638012041)) (lf 2007157) (lf 3260777))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 122606955757610) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 7305793452179133595690) (lf 2040033) (lf 2040033)) (lf 114852675792886373586534460)) (node (node (lf 5570256915) (lf 105565599039546) (lf 5570256915) (lf 5570256915)) (node (lf 11511056563710617616408) (lf 122609103372362) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990891) (lf 1099005860212703292) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 1269787) (lf 1135006070465986612) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 9002893888271801679880) (lf 1728707) (lf 1728707)) (lf 68727060930637) (lf 3211591)) (node (node (lf 1400995) (lf 1044957718224109576) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 1044916484659019796) (lf 51132458688581) (lf 51132458688581)) (lf 16980549861) (lf 3277173))) (node (node (node (lf 83572078723204) (lf 9150485864056349065240) (lf 83572078723204) (lf 83572078723204)) (node (lf 33538661720085) (lf 1044936275599810616) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967331868826) (lf 1044932977064640562) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105595)) (node (node (lf 10182836931263069331474) (lf 119860189937736) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550665754) (lf 1099005860212703327) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241445) (lf 9003056054142271029322) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 51131384569877) (lf 9298059838636526469184) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 9002749779680795328532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943823) (lf 3162451)) (node (node (lf 1035927981531652258) (lf 1004413777510744084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714439) (lf 828752495416639524) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p20150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110e2528442888f1294223444b894a112a222c4a508891126252844887f3129c1fc43d186aa0f421e6c3550799108e1ab8422896b128425a44b3894212ca6d3c1df1b9936960e38dca8e2f12ac38b4da3867636926cfc1dd1b59361619e8da683d30bac6d141db83b607a26bfc1c5096d35c63568d7086bb0d746bf4d8186ba36026bdc5bb1b0935e61ae8d789a970d446a541eb83b607aa6b2c35d1af534e61a98d6486b30d6469c41ed808607b269ac0451a6908de1a08236880712bc201420b83be082a107c1df041d08360ef820c86df0d641b7447b895611ea1eec35d07b90f5e1ae83d687ab0d741ea4d1583c23452160c33f05810b1619f82c4858f0cfc163430d867a0c32185c33d0615080e0ee820283ff07740ff421183be084212ac1e104a909660f0825888530d7c21441fd83ba07f21c7c35b071d114e2568452857f0cfc15f42c3867e0b0a12ec1e104b9095e0f0825684b7078412d421383be084a1c6c35b07190e261ad838887170d6c1c543d986ba0f621edc35d07b50d3e19d834e88ff12ac23f447d895611f2240c4ab090134461ae8d10818b0d6c06244e183be367a00fc4e1003d0a5e281829683df076c0f74d6b83c235aa6efc043076937763d486f18fd61bc26edc03306d537660818d9706d5375e26d85e49bab1cdc3c6c7af0f191cce3f587329ba7173c1b58dd18eb21f826e7c0d91b713736116809d041d0e4637587e0818b01a4290839081830314060802686d70d441b54dcb89421ab425a4dc991d2214416888d29b8f18d433246fb8e9e1bea6dbc1c71b6d12e625084b89b8b145c29e4dc38af215dc2714dc18f521fa63f587e89b7f36fc42782d3109536fe16e82d511a136f602e803900fd36562828d949b771a0434486609b730d4401981011b2e0daa6d9cdb310bd36de25086ad096a35dc68b44dd807e022200fc4dd003e080a187c33d061d36d60cd81a502b91c6e3a2871a9b6723d416888da9b63068c0d8815c9b5f36a40e481a5031136b602e82029b57147c28d8698849707641254da9839205726d3c637061d35be3578d6e9b4b1acc1a746d58f461b526d1c33b039e0d3a188c33d0621368619e86370621367e2ab80a3042107c60ed8503051e07c26cec4eb0a65366e1cd84eb06d536660ed8d9886db13c41b647598f461d620f7c505008e07ba375c7a30dd507a602081e89b3301040f84d978eb61bb63a286ec9b2b011c6944d9389b2136c3214d9189a613543214d198a4234626c7c68f0d161a240fd82c7035a08da0e8c33b0d7a07441a74d8d8d66199a6c5c56f067202dc11343478d3e0ccc0e3832b068d361e3508344896f128435484b6852f076c14b8d869b130d6c25784ad07211cae3f8872a9b0f01140f74d8581ea10a2154c33705511b4636887529ae30ccc6b84d83805e0da26c0c09b07ad35fe0b8816d07ad1c8e3fe87229afb1e9c37ac7f70de902be319863109c502ae0558013015d08060ee82009af7026c1ec4d1983ba34626bcc09b07b535de3a587ad8f5e1eb26bac4ff1ae701046944d71838e0d2231fc33d0c7e35be2bb86989adb17643324d6b8b7603d412c4d6984e203640814d6789da079a6b2c51300ae0e026b1c7090da31fcc3684d61877e020a6afc75106d5357631b86989ab71abc33046ef8f121ff43774d598d821d421b2c35106c9355e32785d09aab00dc0544d5386a20db26a8c0a5030a061c0d94d4f8eaa1f1e3f287c69a9b162411e471989ae134c107414d829a1c62363c6c70fbe17420a1c09702851dae3b5814d8fe21d420a1c01b00260254040814d028606ca6a5c4f500660db26a4c0db0205350e1ab859f01b6108a6a0c1031a7b1c34374c7cb0dd134e6021836e98131bcc3d787ec8fbb0f0404347178c6a11fa0f5c4ff03d5022604c80a4810f022400880868d970d742ab80a307b11b0e27486d10daa1b0c36587dd0f82173c262853283db0d6469e40e7813208ac10740e581ce03940d9402980e61c5c0f68029005a00ac21a8b7c83db00a4017802d183d00a669c802f00562f0401480af03b600a40f6802903b6140c67a8ced0cd232f432981e9021e2182389cd430e251c5e03a807301721c5c604802d005600a4054809916de08645ba4c098e2e10d46044bf3895e161c2014bf184322fc2335cc1104322fca334c6690cfe19aa689c1e10522344a604c02f005a00a4054809917db302410c8bec8e2f34e438b802f005600a40548099171e08645d447178052076c0578d4103d2043c38b88509a83076c01481e9021e214a38bc1db03d2043c6a046cf8d9e1c5a3b2c7a30ec9351e3f8876a9a8b0a5c3aec5031a491b06360875c800f001c000851103e9350e3f887ba9a8321542b1840710b934fe3f887189a7b0ecc1b747858d8e1e1269dc50f06fd34e60148d378a0a34a23dec6c30f790ed627e83b48e5b1b1c396475f8d861d7a69ac1db052607a2699c4ff1a510ed61ac83b506dd34c62cc853a9a5f076c0f44d2d86b20e841b747718d961dc2695c6a30c1134a60ed81ec9a4f1fc43894d2583b607c2691c5110a65348606a8d1f8f561b763e986dc9a3b04b40958026824b049c09280269a3718d40b8847e9a3301a41014d1786660d1a68ac28901d20962689c0e90b620962688c16d02e20f6a687c6870cfe05bc187436786a20d9a686c1c70689) (ReplayFast.packedGroup 6 0x187a732ce6511713a8e028807a9ac700c409e8d629d43137c2f24e9f806a38ae71581e69d3b014409e807a9d37104474cc45d081d0bfe17f85329d2f15243804e958a9a0f3a749c4d907b13a463c287629a7b00c413c813d1a793a3e0408e8d8036029a745c3fb0d950dee287837a9d131134743c05f071d3a16049854d07a10ede01e83b706dd03d607a85bb04b93a0e01e836e9d03140c6944e7f867a0d0473c4e7d86820cec11d4e7b8b62095a6eacdd51cb139e604c820a9a7b040469e87a29cef0e642878051070139d60188e73820234f40f34e71872a143c6ce4e55806a3952737c515071d39b62d480e1084139ae0f385cf0f721c321dac03d076939a62d085ce9ccf37542244e6590920b4445e4e6388ce0bc23aec03b0eb91f4e19387d28b6b16e42da4d0d8a020d62303c5e90c0d0fde05f83f68caf343432b4d6380f6358c0f34e61809e00bc03d86d106cd397e08f86a51cbb070409f86f10f5212e26cdcd9b069117e62fc82c69cb7071425c4e598bda048c1554e57823e17a42234e5589f20daa32dc3210cb5394e68e802704a20b0a728c56d0b21393e16a811d0bd60aaa726c12f08a5392e2f4860881df03cc07781b29c930efc29f4ddd83823772723c33d02de06ca722c16f0621388603b8e209c730a347054d859c720da22a0c16f1b0914fe29f84d10a811fce6f687f29c531aa40e28e288dfb1bf40684e43806e0292720c04f03ed26ae03b8140915f06ec3f948a9915222bc24a89aa9153124c24788a89c7f03a412a4e3d885210ea6c5c1bd1c511c961038d8b0e4a0c026ffc16f03111dee6ff877a8e4b1cf4392465b82c218a432d81829b5b15846d64e3b809e14443ff42ff8f7a1c0a0b2c16505fd38e62998e378f7a1d4a71ac68f0ccd200601c8801004d343668684b49c671bc43a383489c63140c6cc47199a5e366400987189c5f1e2c3d447938f261e9a37ccd1703061be43a54e2d81720342715cdfb06d538a62b680b90dc1389e3c487a50971389627f853c9c4705ac0b680269c4304740a042bb83660aec11b46fd8dba1bf23bcc7930ef136860b78da09c3f0ea42014e1d82d6042c0c44e1b8ed60daa70cc0b71bdb37b43d54e178d021a2433344319b8e10c40c44e158d420cac6f24e138d62384631b86669c1f0f141fbc57307ed16d62da86989c1b15cc1134e0b808a3492704c0b70ade1b82703c0b701a1381634f84b49c07058431483009bcb070c6f24e01821a041c0134dff8f1611226fec07701a5377625c8ddd028137ee388875a9bf301dc06a8df79a3e12e26fac1ad02b918be31783c508e537ce1a28d67028137c605f83f89bdf15843704d83837635fc6c187ab032237b636e80d09bd717b409184489bd3135412c4de7807e029a6f2cd170df7366c068465b8cb61bec3fc46f783061bdc0684de382520b126f0c15b010d373608f8140890305c42404dcb8a420e3a6dfc62708e5360e0dd8d829b5b1a746d68d7e8b2b05dc32084808b1f1654338858e9b6706e46d94dad8f4e1eac3e487cb1b5936ce3558d169b5b196c33b85909b371b7c3a547ad838e1ab468b871f8e961eb425c42219a2e088438f87489b0f00ec6924d839afe35f40c14d6f82c2060a6b4c09b0159359e379874a9abf12d43eac7ad0fa908a62b982288def1b7437b4d578f0a1d5a6a8c62708e134ee2c482409a431e2c2234d0d8f921e9a402c7590dfd200e0e28d210969200602c805b03651ffe36286fe8e431c843fc47d79a4235fa3dac1990f691b8606885910dc21f5a3fec01b00fd1fee27a8dd28fef02e406947f5807634ba3f9c69f092612d23f8c4f51abd1fae01f8d508fcb13bc6ab47df805e366a319c6331add1f666df8db28fa70ccc6c3436d86a20db23e8c3511b051ebe1a98d3a8f47074c6b3477d806635a20efc0371ac1039e0ef80e686930ccc1a442278672089a104c1d704110f4e1aa83d286f70d4c1bd438186a60e02155c337055507de0ea81f683eb07540fa41f383aa07ca114c33904510f3e1aa83ce855b0cdc15642a7866e0a9a0f3c1d303cd09360ec824c84930764124474f866634321a2c33306890da61a8836888430d5c210437d86a60df21bfc35306fd0e0e1a98382883b0d5c20e441f86ae107a239c4a308e50fde25383f68dc71d3c37140e38e9e038a3a6c74f0e991d0e3a787428e431d3c39046e18e9e1b820ccc7af03311be63d786f88e8b1ebc3be46df8f5e1b7a379c7af0de5003e3a2800e8e231d1438846d78e8a1b5a398c7450e611b163d186c48f431e8c3d047cb8fa61f42393c7d30e4d1c7e3e9871e8b571fac2d5478b8fd61e2a3b4c7eb0ed11f263fb87f48f271fdc3c947758fee1dd239ec7f70e791c763fb871c8e0b1ff438246c98ffa1b223c8c7fd0f211e263fe87888eef1ff43bb473b8ffa1cea3dcc7cb0fbd1e7e3e5879e8f3b1f943ce476d8fca1db22bac7f30ae91ce63f987388e031fc438043358fe20cd23bfc7f10efd19f6402867c8f6f1ffc33e47b5900619f23d9c8010cf91c163fd867c8b571f642d545758f9215d2267c7b7099d1c0e3da84ce8e031ecc26746ff8f72133a0ccc70303311bf638081988dc71c140cc46cd8dfe0662364c6fd0331038e37180e2801f1b3400746c58d92003a35fc6c5001d0cd635f800e85ff0cd417f4301866a0c02238c4a308e1)) (q (ReplayFast.packedGroup 6 0xd3c0228d450956226c45689b9130a0ca44ff8a6c9137068c69a8685069e01146a2889b150a29b410c808914ad226e254889b090e261c4dd832913ff181455249ad85ae26a609f8d67068922ae34686850952068c0d584ab095e28345028d77141e19843278d8113fe0f8c4d489ad090e06244554d7780823a02689c11701552c0671b8d9c946b296c0628a348b93193c2e44afd886e265a579c59f0b9d2bae1cd87d095b7144402781f495a70e6c7564acd95de181453d4ab98a22143c510ca13018a288254dc1c70d5a0d246bb8da493f712a425683bd02b611a220dc33508361c024f5c4ad095e144428789eb018a27ea540c4ad095e14442878a43018a2b02504c4ad095e3c2a4efc4ad095e144428789c3947e0314554408580ba02124cbc4ad095e29540628ad281d712b425580ea92e301146974961895a12bc288850f0e87292c0628ac88c9b012425684af018a0e2c52583ad009e276a2d1c46308250de62368ede852316c4074829104b50d9e1578d1280071d0c25584af085a2bac57980031e3a0de2001c743086e282400184a9095a04cc1b3839308d21864540813d13be133601b808086f31d0c21b8a09000612a4256813306ce0e4c2348619150204f44ef85dd1c0606c434984ab095e017c02e8acd058a0dcc4b882cd12c10d9e3a18af3085a2bac7838adb08da3c1c56d8f2d15721d0c21b8a0900662bcc58083670ea21dfc6a380031c06047c2168aeb01b60d444e184a9093e12ac21184cb099a168c78480bd07a202441bc8acd08920ea43c7899703821b8a1bcc743085a2bac7968ab9086e28240198af316020d9c3a8877f01b6108c26683510eb6380c7848379001e169426084cb0006270c24f809115fa1d543e387570f3e2a6c24c8497036a193421f4a9b83822a6c21f4f0995e62c0425584af1341380e25584af1e361d0c5798b01085a2bac25684ab08da268a580cf2d15720f7c78a4a9b8d521a7c2b34a6b8b3e0e446a447438f2e2ae43a18f1f15f91d0e3a18ab90f2f12a425783b308191d0e3a187971e122a023cbcb010e8600cc504842f15d6167c00284f5000604cc34284a9095a1a4c25584af0592187c234839315e60d943a8877f1e3a108a3cacdc10c191d0e3a18a9b15e611b478a405580aa0cd23a1ca9b160213d46a987570f721d44395875b0006270c256849f09562bac1af8d7b14d6014c2178a0880a7168437684f506a209c43be80d90ba2173c0da81630b4e0934125848d08e20c8408e87950f2e1ccc3a186e31c9e014c7014a9b960213d46a987570f721d6c37687510e560d4400189c3095a12ac54d8aeb06be35ec53581d90b422bcc2178a0904e21df406c85cf036a05ec12589b3092617424d9c4a9095a127c25584af136a26cc0918e57017a1b363c586cc95372bcc58084f51aa6167c3ab87b91e4e2a6c2e84f2789ea354c3a8877f0b3e108c06d8003083a1d5c7938f291537194c54d4f298f3e1ee427a84971cbe1722517c5ff08d1000e7838adb15fa151c7968ab907c22bcc7988aeb08da000c5178b010b3e108c006800507a21dac1b64a2f9e523ccc517400387c2151c3c187850eda1d5c1e8800306d93ca6794829714113cce57e821b15353ca67968ab915e63cc45758f0715b62bf41f0803301b63ca41b64f3195fa3c1c56d8f2d15720f8425684ab06be35ec535842f141200cc06c836d0eb61bb4080825f04e209b45808e31145d3cbe02f8d889e5b10ac575843316023c1c56d8afd0d1a1a142558af30cc20f8c236864f13513cae2a383e308da0f32794c75b0dda03f40bf8a9a8d8f1b1c3ab4f2784ee2a6a792c4df08513ba6774875a9e4712ac25780a30aae0f72790c5b104b510fe220843f07ea0fcc3da4d2d808e14146964f1f9e0e0f8456d40bd817602f419a4f1d88da3c6e6c08ada9e3312b42558f049e2f0a5c33043918722174278acf0715b5383605f8e0c9e2717843304f119e0a10ea787c4a9095e1032786c03b03e13c2e1d886289e1300d40198a2f1a6a2822783c4ab095e3602751c38b07120044268836e9b171d6c36b8d8b1d4503ae07584288f7f1ee43df4f0586be35ea781c28503cd362e3a987bd0eb61b5c3a886c10a1e3bc402885311b1601e2314c05f0715169e2d386290499372e0348dca9e0337043044d5d8d5e357277fc3651dfb38dc2984efb80ae07d229ec61d0a793be626f82109def1dfc3724e919d22107277ac4d904013bce2ab83da9de3143c1cc805106fd3bbe15782028cc718dc3314eed8a223902775c7871dd31bb40804ee78bf63932772c4d309a20fec1c68ee380360f62770c24d0efa0c842e846f989ee16840f3824b0e561c1a0dcc1b90df13b7e07085a908453b763a687ee9db70cfc19d82f09db31a9c30487ef0e9a0d2276bc6a706913b561f2836c80a707540468053001d3b4e23684229da30ef40434ecf82063b360bc80ac9d970fec2074ec9827a0e6c6dc4015802a00840544ec7803602a2762c17901553a3e01b8e8e9d8712942104ec18fc61c440f34ebf80be00e275ec6050b9d3aee12e8eb9802a00840534eb78a1e14c275ac05d00713ace0f38dfb06d13ac6017836b0da201e2757c75106d53ab6017875b0ea61b5c3de807b05aa3672755c0e904b900e601c8153077a0202754c11f1c963a9e604813e8d2b1a1c34a8ea58bba) (q (ReplayFast.packedGroup 6 0x167c2d081531af601f2089c54d01ce296a05dc03b1a51021601b8082809b149428485110a1e01344fa8f2f148202143eb80bb00fa04dc0a889868177149428485110a1e01344fa8f2f010a1f5c05d898702262bf205dcf2f0f8d0216288850f009a27d4042825f0a12290413189851b0e1d7426a899704fa09c44c380bb00f9098e136827900fa1b0c4c34137810a14941318265139902ee52082af04b20074777404d810a143c2888525009a265c05d8045130a03f614089ba8177143c288804d132e0a9c042825f0a120a14138898500fa02ec0088d2e817736247778a4080fb12b42578136809b143c28880bb13be0e6c01789bf0a1a12fc26284c7099212b424f84af086e27ac216836b12c2054c3a880db0efe1084211846d08de2a04791804d027204d4224878f0dc6012c19a808d14690136288850f085a054c4b084c5086e27ac06d80bb13be0e6c01784bf06d61d443bf842308de10843ad86d70dda26fc286849f01fa01f403d81b7009a012c3668448854f143c2888525130e044c4cb88ad0a1e14444c38113132e021412f82791c622612089c0850a4a09ec13e89cc8177149439b85090c92143c28880bb0866265a05dc0850a1e0a0c54640858a1e14442848525022602ec4ef8649148202144fa82a70e6f10d43eb408582b60ee401e8084854f00ac28785110176277c21581530a22143c05d89df0a12192454682a7132e12fc15589608c9312b425783a307110aae0bf865314d50a9e05d843313bd02ee4f380330a1e144408982c9137e143425f84c5098e132428484ad093e12bc15389970c3219241b587510eb61dfc3768737018a3624504804913ea0aac51b8f190516054c06d8423084236e4081833502c6047c224813912c602ec366473793ce00cc25f81130a1e144415389970c3219241b587510e560b2428684c50a1229044ea8d9f13ea0aac53285b10516096400e8202855700cc1b587510efe1cac06c8db9049604d41558737085a1e340a984490841275615182af14ca036412546498a1e1444089839b13f627d2153c9e70066143c28881130a1212b425789d5130a0a9c1c9839b071227d4520815b00760212153c9e7006627544c2850f0a22044c286850b097e131428484ad095e374c30182a714820ea41c442a780660dac3ab87b90ba2374c16489bf095a127c25780c50c921ecc39989ff14ca0a9c14382af117127fe019836b0ea21cac06c824b1c9e36e2324c4af095a03143248a8c937f12b425789bf018a26f24eac4bf13a9279e2878511097e149402287d7130a10dc01a899713ab38ac25f84c50a5239aa4e6c04513091f1e52086c380ba3bba349c75503631f1c2b3413794ca031451b41138a22143c4c381b11e3204dc4fa81130056054c06d8a0482a712b42578a47018a2b12089c1130277149445641138a22143c4c386850d2614944cb861f0c0a233409d87d70226279a09dc5110a1e261c4cb86050d0a1a4c292861f026e27d425484ad01f200ac09e8db108d228141c9800b0d8601ea09bc5110a1e261c25f84c50d0a12a425686930a4a054c4f589cd13aa04dc4cb861f0c0a11a41c983b91ba6277a09bc9d503623c642878a09158a054c4f589cd01b614444c384bf098a10cc4ef81370e0e1c3c3bf86eb0eb2108c0818d530916258209bcf190a1e282456289cd01b626fc28684bf098a131c264849f13fe0e4c1b58db90ea21d6c09d81370efe1bb42118421020611240b1878f0dc602f44b1828f03ce26124b1c4a9095e258c243896093ff14442878a091482017426649d583623c642878a09158a054c4f589cd01b614444c384bf0266040437486eb0e1a1f844ea899703ce3c344c249d5897e131475e49cd939a00c44c2415382a6279a4e6c525008a00cc6ca89de8363144428789870a1206c434982c313fe27ac4e68a41141a00ac6cf89d4941b1444287898713fe27ac4e68a4103621a4c16185091b3e27fc4f5850f0a22261c4e68a6501b227d4502c13d0a1e144425f84c51d9204044ef86eb08661f8475e8996939b144425f8509095a12bc0628389141228dc4e683930746036409e8db913bd27fe0d886930586144428784bf0a12149407c8045130a279c099815313ea00b40f3870f0daa27fc5208a0507361e5c4ef4a0580f6012410149ff895a12bc1c48d890726012403d49f5895a12bc4ea80c51399279e21b852501f201144c285110a1e261c25f84c50d0a12a42568693132e187c3028469086a0e4c4ef80351ba526ee54684ad095e031451d4987895a12bc53a80c51471261625684af157125ce04c820e8c5312b42578628915b10dc3eb415182a236f23ebc7d7141922ae25584af07a91f5e02287d713cd226e04c80a88faf086c4fa42a5838a1f5a075c1d709ce3a5a022c68d0d0a22ac78b88ab01d601146a282a5160a2be432a8aa4854b0a94327865315410a9657b8651153103ae455804500061a143498d451a6a187c0758af715f229f430282a51ae6134c0738a5f04322a62152ca7d03621a4c1628a4b12e60a9453480e9051a37a471c40eb8d0a1a4c0228d451a6a187c001889b115a03ac4c289bb15262bbc5668986937711b44dd8f07151d26ee00189bb1e0e2b8a4ddc605130f09dc08b88cc930b29ec783846d14f103ae075811709aa382a456c4ab125d226e0d18d350d0a) (ReplayFast.packedGroup 6 0x168e22f85a28f2b1e5425c49df8bd618324eac9d518360f8c60c49d587c20f9461249d3805e274a402c8051a95274e03c86d18da21f424e6cdc1097127263f487ce938723dc18f88de937f047c6ee49bd92720cac47949bb8b42036412649b39dfa0da24d3c65316cd0d7e06c835e934b006c10749a1813e083a3f8c3510fe1265e0de8df8931b13a475e45c989de17224c3c1bd1c411b4e07886d280a700c402942ab89d60aaa4c2c33d1ab918be05f8e0e82d305a431748ab89f222aa324c5fb0c911f7e1a887de8e9f1ab43a74963807634ca4b0c0f9008907a635981e8915b12ac68d48ab806a0da2443c4eb15d50f0627d861707823712408c5eb05511f9e212847f82e211fa3ebc6910d1616f46e147c780ce0e2a39bc51907191c2603181b28df314440fa46d3835606a4366c5b504b51b0e0df813e86b707741ad8521015d19262168e4c8aff1e743c145038a060f941f08cc68a0732e41f18cb4899315fc27144c781320842222c6830d16198221fc1cb069d10e60dd818286f31a94725436780620a14535435f8b42092a188c6a50382389c72b42ab872a376a153c485110d098e06d8ed282fb0a2c12c417b81ae10a20a9c5b10bc9007e0188d4103cd007600e8433157a007400f8433143a086c544401f886614940228503003a10b400f8ab101b601f44e98399005602ec538813d1d3a1b4c37482a7020104ee72580fd8f121f9a05dc503052a366200ec01f072a13ac21680bb027600cc1b5875b0e2200746bb8a2700a709e40f3401d803e02ec09d8033072a13ac1b5875b0e22014c2168a7b1aee289c0f3825f04da0074533407f806e01fa05dc52501fa10dc3eb8033003e0e54275836b0eb61c4437680db00a635dc05d828b003902ee05d810303ce28ac0bf8a18817702ec50a827f14c502ee13682691431007634681ab0b620abc12c8257003a02ea03fc05d00fd044e01b805d0106119403f40fd9aee007c1ca84eb095212bc29284370fae00cc1b5875b0dae1c4407e8a17081a0ef474e89c881fb079c13f827914d9031604c822b0415014e29280530fae0114509842f148e13b40e9801f06a6013407e8a550b3e10d451f8395018a0dac3a887010872294207ec525115a014e525801f0f2e28fc1ca8525018a13ac1b587510efe351c0298a4701fa26f425584af0226360452141138952127c25584af08da0f7c20f89a5084626844c684cb0b4a119423183d11102269c04881c10d4a10fa029c053085628fa029c1130726007c1a9852509d603141b587570f721d6c37687510e5612b4255835f1af628dc0ec841701fa26f424f842d1496295413885a100a5044e00f8525085628fc27580c5072a10ac51f84ad09560d7c6bd8a3701fa12a42168a5504e216846dc8dd3026628ba07ec4ad0956036c06c8a471e0a28da062c033006a011450940bb83fa08ac188407d8a0602ea00fc01f09d2265c27584330889007e1b389f50a4a007c07e8045005612b4257807d0226265c215815302f603145258137137505ee5648a8d026f0a0c1554113886601f603e8153085a04da03ec44506ce27d4292801f01fa0114131837900fa044c0be89968227007c07e8503088a0d441b389f50fbe12b40bd87530f7a0e6c29280450952044c26381330c910de600f80fd026e0a3c00f8e3101f904de256817b06b611141b389f50736149400f80fd008a00ac2548997026e0de409984c91ba617fc324c3a908d1132600f80fd0a4a13240224379888a0d9c4fa839b0a4a007c07e804504c619220bdc44506a20d9c4fa87df0eae1ee43ad87510736149400f80fd008a00ac1bc817b159119266dc84c9850626ea0bec3510fbe1d443bf872b073609c47648db9026a19220bdc9970dda1cac222835104c603e44df84ad093e12ac21d835f082e35ec09b807d03b209c4029c77d1ba636e42e8824b02f605f4029849313650de6520844506a20d9c4fa87df0ea61ef43a8839b0a4a007c07e8045009a140c216815302262b24263813d130e0a54692801306f204cc17a82af00f90de63bf84ab095e07642d483790e022b042a183dc898f098c6dc82a784be3662089c36713ea0e6c02685ff1b3903f625684af1441007e292801f0fae03f4217815281fb0d9c4fa802d09da074c0268357054e265c2cf84c71482044c380870701f9044e2a188ab02262b02263c4ad095e031426340fd81fa079a21cc5430a8e22ac52142a786ae007c29287d7054e10e422242a7803e14943eb836713ea00b427687df0eb61c440f384c7054e26ea263ca51043626ea222c4ad095e270a00fc26306ce27d401684ed095a12bc26381e70e0e1c3c386872b0efe1bac3ac87b91a7a39cc08184c9130e04d4062801f00fa19240a986c3088a1be421689968d8712b440887df08562aa2222cdd5088919262d4824b084239642f68e66803f12bc25680c506ce27d478c82af02a6007c1ab87df155210cc4cb81370ba2108c2468ac884c7036c06c826302a616ec03e44c994820d6c1b389f5005a13b40f387090f7a1c343dc870f0eb212a42568d3d1ce6261c09984c9072611a42ff8619132e04dc2e744c9809a12a4256836b0a6628fc2ff83a308d1131e13f89ba88df13b413c8d3d0016358a1b3c3bd1e1d0a9e133827300fa0d9c4c34263895a12ac06b80db0852054a09bc4ad0956)))) (q (q (ReplayFast.packedGroup 6 0x1143a18e4112c2092c1388e3884972be471587570f721d4439586c1153228ac725804515ce000c0268e41156a13ac4b089c1095212b424f8db90b9e174409981b50bfe180c234843b07523c645648a6906fe0fcc1fa85a704962aa41264e4d9e0e2b62725ca991aea28aa720ca991b2a28aa314c393072a18a45644743895a12bc02780510e8505d61c984ad095e0e6c1cb800302ea2b220f6c50103d938e65348f19087538be27b8ec1192d2a6654c821b15ed2b9e06d80d915cd38ae2d0859f15cf29a478c8ae69c4f08e42074dd582e207340c447f9816e1bf20bac515071105ce0ba81728cb300dc6ea463d8c7a1962320c2e9087d05de0bb8641061d18f63fc874d1a2d05ce0b980268c7318e431e84e29c4326d451443b187623a22707c4a70946024c2a683d28b2b16542634b2198c22c846ab4e0b8856275a701c09b1aa9380610d8a869bf3026c6f9c03f015137c604d80a88fe30dec36087f09327128c25284a1132526d614287a29327264c22e89b48b87170c3804de99dee35226eec59f0946129420e457f894612942cf8d570afe10726abc4a30942355a6eac09b004d355e327849698c3129c251854707990dee25384a506f5317e6ab8b258946129406d841e9643351c3cc4b1f80a20df21e8c54707a12b4e288804f0ea22b4c6938e4094f729ec717844894f300ec02e80828be70cfc2fa86988a43028c779406980d21482011c5f30c3d005e00b80230151183e62f8c6107322cba2fbc5f714f2183a290c521071917de5928b1f072a2c822dbcbdb17820f7c5e845b38b6e16cc34c44538bee1a642db84528b5f145c10145ad8b5e16b434c4183836e0cc40c142298656345a05fc0bf0451374e2f885ef09c50d261a481930e8e1bc44d54d9b8386366c06947358e6a040a53ec11f14f926ae0de89aa9b831aa472d4dbd875a361a1a0c4f50efa16841c8410d8a3a1a62083c10d020e0d0406081b302da38026d8c52f1195182e27082368b2714bc305859280c7018c1c54da58386345a2c9c6a30b25367e6cd80d09b1704a40ae49598a5e18324a6cd8b129a0cac4ac4d8b86460cbc4bf4d89822206226c3c05f010535f62ec86689af717843344c23838e1d163568c228e5338341fb87450e51007600e80029ae313e4082c0db1ce903fe082800501fd0bbe177824086cf13dc1b34c3789f230da6b7c5731be11e8e01687a2884f18e421344818c6a1202528c5fb14a1289e2908a269acf0e646c5441b86ae106a15dc3410575358e2f082a08e6f0ffc39b4d5f9aa6125c6aec79d0ea9351627c80351d65146e28d81fe8b231aa46af859085a723a448282d311a53506474890505ba214269ec8f111ae0b4c4994d3981263a52699c85312260b744754d2585420abc14f4c3789e213ac61b4d1b89da13cc27c8cf099f3146c1004ce58b42174264bc59f0ba110e60dd843898f3307c631821519791fee01987fa98531a2c341866695632ac4234460985aa18222c9c52f0b25309635583488fab1f542c74c238e3e35c260cc5e9088528763528a1c939b1a944e68378942f3b7450b4c1780ae07da532c11f14ca392a604cc9519360f8464b47358dda1f0a393c7270e69300e5d08c7904da2ffa600c1c709711e5635285e90f292c160878da894ab093c52a830e94b7015c52d4afd872a3ada4aac5b104b1254e4ac8955090a254a577c519071125be08f811d12dd03ee08f80fa95d71a9c355899c95c7025c04a81b2959b010c0524ac58aa2083a560c09f036502b60c280ac94ab069416149c9891e12d24adc48f090a256a305c9c90c151e363c6874a93bf01040444609823a17ac30449a185ae2332186c30d13420c3a08cc03f023126a60b7824f061d160e0ee81e1058113262c184c88ddf06f437749878bd629544c34427884e11fa07dc1bf01f60c944d4466f85a6277a307cc23072e3072305c60f0cde182a55cc5e90c191de606581b2887310e4259462f813a083a0b4c1690ef218ba3bdc0bf02461dea51bc11f146d2a262e38a888ef70dcc2f6877a884b10942344ab18856114a212c4251dcd2aa60b08a148ddf01dc37746099d4e1822552c6a509712a8609782c6950b35f45424a938246111a547c2e90c3d2a363528936887335f421c4a898cb219d4304477b8ef60fe2377c11f15021bbc0a04a81823e2a02542c1bb063a35ba3a7c3230e9d2a061b98a7d8bd2112253dc6a9097129e61cd8399182d29d601a8d5294e303940984a6d8bd60b543064a678bc6141a532cc090281298e212846894b7144c1c14a5787c20db252acc090c11294609782c4949700d40f34a438d4a290a523cb6b19e20e5c67c4a43838a12e468f80cc9483144c77d4a138c3a284a51fc61d0a7d0d966ce8e3706c928ee0328202947330dc593839b183d0bbe29f82ef010d28de0df8df2946b214407d8892945f15842b1899093ab27546148c1f07be30ca513c069040128862888adb0e271c4c2984a1d8b8e3c0425c4a1980ce11441c7413f838217ac08e86a509721ea437887330fd2204409f82710c11285e34d85c70c1128562f5811d0f69284e30c8506941f1a940e084b8941b004474649fb980227ec58d4a0987c21f423b2c7150eca34e2502c0511d6127ee1cb8c0293eb0dcc224474f838e1d3a4f5c0e904b1279e1cc839b19c91d3e356871f0e9d) (ReplayFast.packedGroup 6 0xbca255cd4b00663ba2254ca4b09f237ec53a448795a6221a1eac0b90ada37ba0d1c4a907aa243c24383d5095612143a782c903460f545f985ed0d0a0fce1f9898110ea0b6c4a746858d1a1a146b6474f87aa12ac24285ed110223043a788ea912b045c58045ed8d1a1a1478941a38346121a0d5c0371d8e020a0d1c1a303563622242c915090a2432243c5ed09560f54243890c91031a346c64797823e3972153c2a711011a5e19187ac8bdb0f5444a44af92b6257a1eac4ab095e1a5c1ea8a9315be1e5c2f64a9387c60f7c3cb8abc94ab004476346978d2e1a3478385590bb617b456f83df157917b61f283e31559176e021889a87f306f41fc42c38bda2a4a0cdc2e103362954161867f18cd17562ed85d509c525a627a83e50c9e1b1c1b6495b92b6257424489689d1b123c6db4709823a047c28c41838dea060a033c0670e113a263598f129d0326a41278d1d1d0139b61ed85530ccd394e60a827117ed10c60e586b302e210c44564e4b88363aba702c0c7004d2be61948db6942f05c473647d380be3982000c00100160402056c09701591d9631384850e0a1e9470245378d221a0c30f43f98172047c03b83f91c9514d62478af88a331d9460b44bf8a6e12fc29a410d8a32043232cc2d9142e1f4a00cc0190cb118e600c863882e700640b94e238032388a6e9c0191ba5041e00c81068993006426447d780321f5a715c0191ca5200600c88009b8700646e140af803202ba68ec0191a39049600c8124804f006401344e38032138a3a1c477087506a60d48e2a849309ac12442e58d461d0a07dc6a701f505d6172817498031ab460041c789da014a022c1c700892b3604d8acc812304ac048482187422082060c019002e030250ac33714292a2634d8a8881f70b7407d466f8d4e19ba09fc2db027d3a0634482c68e5313c42b343c5878a1ca2739c5630dc139b60e48d889cd702e46cd4c2583863092336c0b91c29197e66d8c0f04de31f22c0c581046d197632f866d0cb927d6170843e83371a24340819b061d0fe61b987770f120fe433c89f49bcf11346e54693861e0c2c261c55512e503f655c80fd14f9050e04d8de680b7130c34940598072050c02d80590fd52b266e58ac91bc5399e28884ed0a6517c62f885229cc300f40414d519aa22d241cc8cba9aa30e5c1ca8b52999713d41b54c67833a0d3a38fc1c70e3d1c0e1cd8c668da317d41624625805e1b42311c6250c461c0a402c447031e3542245c5c50b8220120dcc16309160ca40dc45038a06332c65e83df19b137b66f684b29cb30b241bc4e4f886e19a21fac1c507e91c7e34f871f068d393635d843e9c971b640664e41849e0a7271cc7871cd938de0b78b009c670bac0e84e2b83561a62525c4f914950b062fa82c09b73349c60b408f82de0c2a02ac08f00a90b7e19b833305bd368e007877307a5346e1f88d38941313c450446d18da201ea60bc513182d05a6241816898e707140684c37838a1e4e6f684b48ef71e4c3bd4c1f856e080a60ec1c50b21066e0cd834e97f708e42d14bf38396368a5f8c6dd0f5637020d2c1a5033a06222bdc57b08052e7e0128cd918ae085c6074025804a2fc46194025842a086c6394019804a00640544b7b81922fca0bac24f02e92c060e5818895f3157c2c84af78392391a573cae705021dea573cae716fe09ac5b84ae784d20a0c5fe4ad9849e0be2564c51d0bf63a1a560c47508752ad616b82cd11a11de6571877895530b6c45e4aa58bb6141a550c4d31d412a6668d8c37183e139c60e4a71926e0b6c46546638d66198a534c20f041615541874a5f96f609a45fd4a3b80660da2515c4eb0a2226ca4edc4f91d3d27060e28aa4934b04a451d497b8bf62a824b0c39b1602221a4acce911ced22161fd80688147028c2ab820e90d7166429f48219dca0fec1b7801100263a4c1c6479384de0a041428b968ef71dec136827f19051dee5db8267173d1d0e2f489588dfb3b343be418b8b6a097206ac22b1dea039a067c0cf03160352326c337023a1b8a239c4b50f2611ca320ce370fbd18a631b8d8c8b9f07fc0fe84d9134915ce3ea8d7e895b1adc320449f82e212046fc8188813b082c04e8ac08493168417e824887eb38646e043f387e6268444243f385b20b7443543d7837e38ca1bfca7103650afe195831312f5093627884eb09ea342a125c4d1071d05d62fa82c28123094415f4047808e14141b7404d8a2214c2022c1bf0386208200ec5730ef5000e7208ab51c96000c00e81750c52276a00ece41156a2a645158e4b008a00cc001804d09d60d441b580910ea2093400e8af91c56092c56c8f2314be03ac57b424d9c822ad425584af049a022c1eb8ad904970f8457b40919c822ad4725800309d62a64515804500660da43a8809113b63c1c56c837f14be024c125437f953228ac01d8961034606ac0c48088849b390455a8a991456392c022803315ce0d440ea83350c9a015c564424b9c822ad454c8a2b1c9601140198ae700060134275835103ae153419a87010c9a38ac5648af900ae0072048ce4d0e86390455a8e4b000613ac54c8a2b008a00cc1b487511a4e2b9c02683511382127c125801d03aa39840fa833513a604d409c80b701221bf2125c75b0dda390455a8a991456392c022896115f2092c3be8e3884972be47258a991456)) (q (ReplayFast.packedGroup 6 0x243c48c83c512511f1e48288d3059e22fa305c58716f60324305451d94a20e243e3851d0589314e2c38c5280230e3c00d8010811335cc2698041002e026404482111c9a3a043ec4e95881a314e0648236802300441c74beb903620d416e8824841b1aec21f80aa841708ac2e7823b0336083474a820a854f216c42c8483054d173e11585ce8bfb1a6408685fc956b086410d8bea8ba7314c60245cd9d3e0902076c0ed04b913062e984c10b99238610388e085972ad41654d3181322b161178ac48fab1f5425b46d58a2a34c21fac02d1cce013c28887bb0f82349c36a81f507ea01e21a3c74d068d30ee61d8904993b145429d4b1b96362d0410d8b4697ff32745ff4ea181da096a74fc0ab0d6f1adc21f4dd79bae0e3a748c8eb1846243a72ec46305f12b9e01b807f1a451dee573877a9bb32bdc6084dd79b2604326d8c4d11bad26860198dd881db03b4748484b82fe2682165c84b0596213a61dc8bf05b62142554c1fb0be1255645e8c231191095e4aa85b101e303c40768c3b04ad2a264668db1117d291e2a783da9343195424e454f8a9e291a3e4c7e90f922a22424c84915520b744d04aa9955223d259bc5f3166d2b662aa85510c2105de0bb852085a30b4447b484d90ba2b6447945bd8aaa397410844c98d221a2c2de84c8862f213418b886095b30b7449b430f849e0c3c3448ad8946f1a9c51b4e2b91da0b7442a4af795ee09fc1338b9a95ef31fc1368bb2946f0b7451b4059877a016202ac35300a9041e0e481068fa700cc57b417d8b6205f2171c12905c50e9e1d387d29b470d546d149ad837e26b22c1c5831c553a7613f8281174d1ff600987fc97f30a041358bf89d2f0cd475742d9918223ac16c89129d2b136400d82009d2723c449982dd10b521d643a88be93131a944c44ca987c232a2748c0f10365398e35a861e85a30b4443040f581ea0a7a72ec305053d195e34f8656993705fc00f4c598d5e199a55ec469085e3b9a2eac6371ab504562fa8ea48213042408a80268af311a42fd8ab08aef15dc2bc85d50a6d242e73e8abc8bf31f1c2fc48c392f6289c77345f9944e17e41c448bb920e2404249889282e705cc23e48b190a6244c4878e5f121505a646088bb118623244588169118d30ee19e81b28cd719ac10d866b042e31625f3cbe7164d2fa672e8be88e2714443898eec97cb2f9410b821b18752f9e5f38b3898a331445ff821719352b661628ad9058d2cb601a8a2a96332cb458c821916392cb610b821b16592f9e10a8b5497cb2f9410c8be698a7314c10a8c9a9cbb30f410a8c489ca715541064e478aaa1a623d6c8e90f5a24026b8c8e9184624026b3c8c5117222c400e88c2978f243c3d688ea930732f45aa839b19b92126424884f05b2217a4bac853121e244c55688ea857f0afc4ba831f13052efe2d685b5053d16ce41a8077120906be2d685b2834306840d7815c96c72d8c5b383df16b92ee604d8402815b00fc056463f827a35c231dc33d0d3218fc31d40f581ea10ea010c01b0041004600880a8945f1adc5174b6180ca07f246eceb902310b4616888dc966f2af410147ff80a2143c3ff463b8c76138a44ec49311392cc6020889a903b070440e40ef897a115407745b38b6610ea589c4d913cd2c3e5ef8bc107362c52586cb0d177e2c4c1cb8bc6961b2c341cd8395161d2c365868399177104c6054813115bd291e2a9869893cf137c2fe461589a6131a308c6110c2a1a62010c021026103be0d9837f026203bc21d49738c26186c34c470392e6134c6b943918722040a1c3c38708d1183e52389e716ba0e545b0414f8c1e053c3818b30829f0e541cb8b36828b05140a781b298eb35447238cb298db02645344c1f9ace1f7a28fc51f183d31965998b3507be2cba4bfcc6518da0f7c63a48a7834e067c0c448a38d1219fc30f4329865225fc451432986560ca44534e4799820e6c5a54c9d993a0a145d0464189da190475b4137805604da6fdc31f0656237a4bfc33112fd26ce27589b29beb055c0a38ade9bdf09f460a4ddb95be02a26e7ce23036536ae074802688f718e423d44f789ee00c47814d898b6a09621eec4790aa60f72109c309042535b618987ac960b067c6fa4a75867e04a40d9477b8ef6394c5ba42e385c62c120cdc24f033513e627c8a749a47030411b45058456028a032c06500c206ca1dbc505076d33962748d2285df0efc2cc82ee98cf13d46ed435f84e20d7a57bc77d1b2e332a547c185036528be2fa8a8e80cf28bc4c78565133d000e0018066821b000c0864059800601623bcc0030ef12b8e0018af686ff000c1bf409d800602720c5c0030315114e00184528d9b000c36641078006041a56fc00315c516ce00185b28b5b000c2d645f3800617ca4c2c003130916d600185b495a7000c72340ef800603ba400c00310010aee00182ba8fd7000c3f54633800618ca55ec0031b5518fe001863e81cb000c072469980061a620d9c00303650e36001806707190ec628a83b0955b0b74611498189ea2602549c28703b505360a6836a8347008410840038346000a4c0c2711b9d253e1cd89da91030eec29f468589f209e4342487590a20b5c47445178a2e14ea3a7cf2507b90a2614482af05e91a362cc8a3e84df13dc1378ce48d0b29d46fd8a4a868309c41a045ed88c6119417b42f39cc6) (q (ReplayFast.packedGroup 6 0x9666b388be808b01143c6416d808a17b40de883881eb05b46888b13148d02463348090815b0c6419788e6812303d4232846305f21aec17a8edb0676005c1dd83a90b2e25c428380ad05120244159863a815b0eec19d80f508ca118c17c845708ba25c428382390b2e0ea420386bb05ea3b6c07c82c9002e068c056869305720ad4291816904b20a9c45886d107890cee19d80f508ca397219dc46308ca115c35d833b080e102c07a8597069608e417a80ab14aa005421386cd02de1a4c15887788d9b076c366877b02d1109e213816a8bdf32fc63d8271175117b6022878d10ed0cfe189832b11cd094e10b8c54826306f413340f588ca344c07a85ed067e0eec09885070752115c00b829f1a4a094c1598dc30b36148c2f740f582620b841a580f5015504c622b840b05920a1c73e80ab00822cc4054808f013604c43348e910a0637ec5a1413194aa0054170834b02610f1647083c48ff3086459747f396da0f945b447eb87ca0f845e6478d838a207207bc017004e03dc052433d867a36220d1c0ab007e068a2a6c54d0411032e04a80ca82d705ac21d40f5822e37fc07a44af86a20d4c671438d895e0e323b2c4a1094a129c4d8470b8afa33e2257c4af12b6120c4b54115822a232237bc48f092a227a291c6990a4618e2368c48f090626e472f89b68d3b374c73140f79c4603da1eac69d07a9006650680188b0b1614554446f8b3211ba114c6a1045108d62a8823487bb02841ee458183c236aa0dbc1b70ded122e251876488530d442454323813639b20c5cac503150c6e3dc84c084ab0c8c18d416b831205ac0b8842881d303a44f5858104a91b2e5bd823e8ccb2dec11e418b83161a62317c6b10cc909ee1d48b7a846b08d431742778d9609ec13b8def16e909de13b827516fd1b2e5ff8e9d180e0a0c5b9427b84f209cc13d8bb68d732ec4607828519b5018668c8b7b00c104ee2f4811f0276112234ac0f3004d0d962758364867b0cf412a4019802e3ae400c45f992f617e232fc4551c7919060de8e088c1f061c4ed45f38cee16422f8c8a91275146e49a88f712762ab443043079c3e10420fec2b105660c1c0d481b280c3289c0fe851b00c2100a061c0c31c0917be788829e84df1ee413745b99c7e34542c0c5b91c890c1e0d983071d41154e68e82c68a3b2d4465c839b19ad11f63c68a7c88df0eec51f438d92b625b21c4c17108f9096612c865e84cf0ce43fc425997f230d41338c9081e303c412c435d822236a2083c1f90252041c6d443278aa635920d1c1871bb5062e2aa83050346062a165c8f90aca241a010c021015604440108daf01550b061118a20853707143f9424f812a100a0d8c23b0b2e08da0cec5650ba1053e019802f161504ae0d8870a812303a4366408987120e2c26c8ee28043022422f80208113008400a80ab0b2e1024048839301121664095823b0fb234cc5a3851d0046183c2fb86cb0436140a095c6b9087d0246010840b081202242cc86b9002a02ac00b85971cfa10fc11d88751b9235045a382c10da217d428e8aa50b6a093c0d685f109c608342c040898042117c2cb8021097a102404485991cfa02ac00a8091025608ec5a3814f11be3594365835d09b20e34011414f9052244c47588530fd62422095c1d1004102460558021097a102404485991cfa16240e8823b04462d1447c88df013635941ae80a909b201041c68a990c820f9455a408988160082011c60f029e085c2fb40218112008c2fa86b50582166430f80210da204ac790819d069e06b435a823b0b2e08dc18285f28047008401180891d3e0b2a011c0890b32008c2cc80210112162474f823b0122088c64a8b4119320e6c237411591e20c9c49a40238bb2228c6ad40218b32022435a81150b32022434a8b190b32022400b85770d6a187c2f788a3004602ac00a8b631c8a0a6c0c58041053a02a40c3802096c72cc4732889a8c7b1a8431e4643860a190a58dc13d18ca08645b14b198bba02224fdcb1917cd23462a78d788043008456f4729812a2ee21b6c72906d9083673f8e47098d04fe24786568113165c044813f041a08ec5988e948fd71a9c03b8e6a827f022409f846914a208343ec413f811216642348a510ba602642cb859b08d239f458d820d047635c411688d108a2113c3f586990aaa131c1828299027e20c403b885a91a3234c4fd413f9092308c47a884f117a04fc4684b45994232b45a28c4309d62882237cc99192a13ac2374b43926a308c47b4091812223dc19188ce91c3238445a4ab599462d0c5108c408c77148c31d48df91be327c1f28ca893b7042c0c28003004d237e6528caf07be32aa237cc991682288461f4091865e0cac45e40898b3202ac46f83931c9a08ec3ec88490afa101c0488d3308de022455a446f822e097c15081a5085a0b14344847f1b02275428189db043633c42db846f16b92d1e5988ab58082348a320cca7196232945a386411809237e2cc80ab07261624726823b0afa101c1d488df0d962cc44ba8c0913aa2c6c10d8ca719621904652405b86d2016c4d948df802a08dc06080410ba50c6e46f831b11ed1ca66a787288ba7174c55a8c509d03175c2ef84e2993f32841f18c9e862f0c5c427429b85363aac1504e65807e0a82165c2cb1cc9190e2aa86428a3b01a428e48d38c1e086c63a43c5916a) (ReplayFast.packedGroup 6 0xcd41e580cd1b7e0e6c3c6860680eb110408d85e90d4a12cc3d487e90ed20e741cf852d00d6065464b8e5906b901562f486a500de036c20b8179026603fc37487570dce1ce437288c1104607142f684b30f561b743d387750f521fa43c587b10942202c403844906ee06a445688c702ce200c1f480d100ea01520d4c179026601bc07f86e50efe06a46a184468353233c4608823038a17b425987a90f1617a4224837506ee1a9403780db02f204cc07f86e90eae1b9c39c86e50f4e1dd43f487b10942202c403841902ce111c2e28701079215741f3416786c60aac19a860d0166059c16f86e2832b12cc3d4878b0f4a1e4440284190c4e1da40c78195088211cc245839d0792142c38041a182f204cc03780ff0dd21c34460882308c223240e285ed09661ea43c5811103920e4c0d081a9085a17e467441a99cfa116c4628467119a05e409980ff0dd21c34372872b1a4e04440e48809087633bc20b84f70586306460d88b9182e0d7c6258c87055e29e408381a88343116c4628467119a17a441181c509661ea43f4878b14960684221843a83431a9446283930b7e181c1bc8395059237ac45c8d8b15921d74610406f9182208c23088c9038a17b425987a90fd21e2c088839308ce116c03788cd118a16fc21986a50c0e0de45de839507360b245e28deb16222b2445c406f8222208c230846708b6232446688c50d4a27042f487a90f161fa403781a10592056c3068525161a0dc46f588b905ce25520d0c06f1182208c23088c908ce23344e087a90f16116c46285e90d4a17b40d0806b1005068608881c907260d746c581a11b6a046c2248371161a14fc183802080df230441184611192119c46689c10f521fa43c586a50bda116c462811103de2de45ee806f174618146ef8bd880df17a41c982c902b61834588852907321e8c0378deb178a1c1c6e58d2703ee2e0a2fcc111118217b42fc8433177917e62df84171182208c0e285ed09661e9c3ba87a90fd21e94250813302f2202c40380ff01b61b94373877f0e72111c2ec88ad119a231c35285a50842181c1bc85e90a5214b416f87010c5a0f24382854507cd169620c845b1189111e0bc813301fe1b9406d88c1104617b40e288cf0bf2169422345f98efe108c31384478aca195a221c417088e110c0c98397148517b624185b9942e231a2d7c6890d02242c37b43b995be026415885b88637352c13e831b0ead020e1dd8516807b00f41dc80828adf09e431f415780560a147174069875201a20a8cc830b5e2ff410d8c92810b15bc6aa405d80ba02120a3c3a9110903de02e81dd006e01fc0a8814702ae15bc07b86950365175e27f8c9c8a7b088c37c43af89fe14541d7853c8b5f01046418c930432226c627456f9bea1ff2183c0650b5d0b661838414849f09fc00f415f81a231cc0b640fd88be03f4334413180ee20a207ec0fd081210b44568d811c26175c2f0815f08c2102c21981311c623b4411d8bf31b1a166417a8e530bf2111401188f8826335ec07e840b0cd238c4219857d0812389c72784bd0d6237540c48e1706461b4422282d90262174a0afc01504b504c623082f881fb17b474c824f1c9e12f43588dd5034a062470b8c290646376c3688041088a393c25e8189034e069470b8d7b0d62199c3188e99080a30a46ea8323080611546e584790da20f14230845f06e2376c0208adf1aaa18840b7815f0cd216fc4fd823f17e60b24098866101fa15bc4664661908601dc441456f81fa25e44228725128d03f62b7852f0d46251407e8864888b148c281424f880a1ac42198043088a36ec33084551b8e02a452a868f0496234412745b78b6e1fac5de83e31775148e4ea8523004a085410d83df18d50ff625284a3134504c64c983fd026221a443e881f10e2218c392c3190e4904c64378131107e210441c883c90df250c49f894110731a8c09d481d9aba354a0fec021048103c60fe80f08f1b00cc27a8a6a8ef300ec6c3447995a611e21eac1bd07a91cd634f81c109721ea43c58a7d0fd21bc418885e90b9626fc3ca879706f2287403984e91d6e036c39a43918b4203641c845cb823e26aa1a4c1bf0bd20b7476c430d837a01dc35382dd0692366a184c3090d522a32184c9310d4624ca04fc09d0612027c2a8830c8a4f149c2e5474f9a3e033a00ec01d12011d0e1f284a88e331664440427184e226ea105c22b04161c62390c15b1da11bde15b81fe88a3114423445f9944e17e22c9cb57197e0e6c66f418b831629a22b7c56f0b250dbe2aa820e8497092c1b746c78d8e341a32ec2af01e1190e22a8ea286070ac418181b288f33a8416344778b6a190c34c43fd92de21ec091886e842711dc45f410d821a0e3a0d4cd8b1b6a2d82050c3fd014211e40d4409f813e06a42aa8212843f1974390821e8da306a4184820c8d9b3bac6a146c79862085c63843d981420f6223cc47907b50c0e04f83031df23a82349c27119bd1a1e1738de30d020d3a126c24d0d0e33cc2778cf08d0f139c2748cf48a431d0c29045ed8d0e38d2291c2150436318a23bc32d11250a2623b86f7051111de4af889d12b9109e57b8a5f1bb10f166e5823718a62bba15cc4f50d8d03ce07982b886771dec4aa42b9814211dc3a742b39cfa06ca153c4ed09d2139c61c4289914212444b6401d916a248446b801d1231))))) (q (q (q (ReplayFast.packedGroup 6 0x5de2ab8177098d094e284853a846b36545d44085966202120a7c5d11ba21f7a042c293052a001c143825f1b2a08d410c8ba9172e1684042814f12d22ec2042c9f3010908d614989ed046a02145834235852a0a4c0038287171216846ca8b8f04be00bc4b48b90839f0d4427785630ab6221c3a887570e021ee429341af962a2cfc5b687d316b9068e5f6821b04a5067622a8924815f02bc333417b833a078c0bd83e107c633ac2ed86c6833b05ec1f083e319d63654618418b8b2e10520bdc17b19ce0f9467e417b82f610d45e7417b82f63654613417b815633f40bc817b086633fa0bdc64f06ce10ac67d4175850a13bc2cf8d430efe1f6c0ce41738746190a0b6c1cf0d0d059e73e81a280b339f402c404582da12c4022415f86aa12ba052c03f014a061c73e8a8e815b05d4187405b89ce016a03cc1bb09222a1425b406598ea1eb2026c1c51bee057a003c23517862f8c00383e117a62f8c0788064800f02b45bf804d000e082c5c34007846a2f0c5f18007162e01a45f080ad1aea2dfa026c0ad16fe001c58b823517862f8c5ca804d170e01a46ba8be080d3013c01784f1110e0e6c28887511456274c31289611a4e16340de86091dd9013603c80ad16fe001c58b8235178605ec0968be1110e0e6c3a886c11a8e01a45e580510a1e0132034c079110a01a468d8bd2825b13fc28b4079815a2dfc0038b17046a2f0c5f184f107260eec1d487d117c22f2c3a8850f00a21b04026c38117c608d45e184f10fa21d6c36b8751005e26cc4b080790c4a16340de8ea90592121c5c38be3046a2f0c27883510ab6082c5ca80eb0b3a0104096804c800f0ef401b800716fe059c5f08235178637846c38bcb072a05ca0bdc25516fe2f8c11a8bc3035e2c5c01785891aea01045f0818b073626cc515850f170e2f2c0bd8a2684ab2f8c12a8217172909565f18065046a2f0c0d78b170b322f841cd8be309e216241058b871442088c3814235846a176c5ca423597c6365410b8b7e835f29541de81f7179639840d741fd81521ca4230840c83ef00dc6de41af800e2dfc5e1816717c213b42c48395035e2bf20bdc0150afa05ec0568b4716fd01960328b7e82f708ac0bd8b9483670ef40d541af8f821d6472a4007877a36545e1800702ce2f8401d8be304821fd46c38087179607a41ca8066800f00ec5f18d951786001c0c5c3e1009b37c45e9400797c6059c5f084e70b1206ac1c98d95178605ec5ca820b170e14444d9804d0f761c0c6938223000d05ee5f18219176d05ce0f182771a89059e2cc8e4908ce1f720a2c3bd14f104b65d38351005e0e6c44384870ea21d6c5c386c11a8e082c5ca81d71d0a024c69c846b07e201a45e5850f00a20e0420d800f087a05ec5eb40f1813603be02080a8815b2f8c032c21b176d018e73e81ae803b372c62980630789006e21b8435085e06c473e803f1be200746f98099012a025c0a2801b08ba0eec1d480ef0156045c03280ac81df006c01f8df11be602ac1d483bb08ba025421b8435085e019421f8e4d0d060b62032c117030e02540d880171cfa02441dc85070626104200dce7d1be6025c04a8145007e37c400e801b0156061c56f8415081a11442bd401b9cfa01946f98097012a051401f8df1002e10bc00d81730132016421b843508aa12ec25e80ef15be0ac418580f1025a02ac08b80fd02ce375c2378c74825b12ec73e805903620b8446e846f01fa375c01140f1813200fc6f881b101d3111447c40c399da2d9c1cb8cf680cb02ac73e8df3012e02540a28099007e37c400e84350362045c03280ad8ba611141f940659c9a074420a401d88b2118c73e8017007e007430e85990b46019400d8a0d0c1e1adc36540659cde199200ec4671a2623740c38e1d030a39f402c8437086a06c400b803f0a0e0b7c00e853711461adc03282550ab2030c0fb4065802e0264013806503f9007668982df086e119c334842f11ba0e240c38e1d030a39f400b803f0c26186c00e8099004e02b4178818b16f62fea056c065025a154c0d9823508ed00761648d1305be119c46e81871c3a116422f84631cfa016421b8435002e00fc07480c101860b0c33480f901e202b400e40e99a260b7c21a84370362141c217846711ba061c0c2845f08c639f402c8017007e03e40d983071a3a03a407883130b460b24334845908be118c23382f304b208e400e43138992100a12cc66908b2118c2d18239015b02b412c401d98ea0074483885111fa1a7c3cb4307830e005c73e83b9082a10343eb840285bf119c46e8187030a11642318e7d002e00fc30780031b961cdc04c809506fe08dc161c4ad0475095600b85371146100c2ac81f78d3a168a0d8c0ab022e076a0d4cc810c9e31f20d0c1b104810596315824702c906560bf818f8066040c6cb8d5282cf09540b389510626252a0b3c31f06562522090c121126a122448741218906121202ac055117d03c60b780e90615033627a85d080eb16d4078406f9e4209da02ac05508c2232202ac05502f204cc03780ff0dd21c3446085ed034207bc2158433185a13dc680405580aa119c466405580de16e406d8179026603fc372877f00aa169421040559182208c2f6806f0b72202c40380550242063c0c986a501b605e409980ff0dd61f8437281c509661eac36e87a50f221ea43f4807506c6) (ReplayFast.packedGroup 6 0x13c02d8b75176a13c42c485630fa21d4469380691742121c5d984ff047a088c0fa83bb04a501a6027802b176614f411e405b81062ecc05188870ea61ef41cd8d4504be2ed410b8b8d005e01a45c0822b01ce08f42c4805b097e19142ff85c71542001a034c8870ea61ef43a8839b03a613c41a88b2d0a2201a4733855b0b85028e5da8217171a020c5d9839b09e20f842b18bad0a0a028c1608b8082032614106408382be078c5da84f106c2166423783bb1742040427d8617010614e45c08515009e2eac1cb88ab1a8a18943a882cd1b71057e5da83e51761053e2cc83bb082904e627e8515074a14ea09ac39307360e5c5d985d7175504065d48b7504ee12a2075c27304c209d45b840cd8012076a05ec24b03f9023e1eb86c2810b13ac6c2407180e2086c10a8b9280e32df410c8b6e8097068c63c402b83d6002623780bd011e012c04280090056097c03884ef0ca23b141c840719b2a010404780bd010a0a5412680eb00e2022c06682710e5e1bac37e40cd817a023c2d0804b0012021412f82fb05fa096463b839b019a0c843e94071811e02140258009005602f406c81d904be04d409c804f00e21cac1af827105460bf41838c691a3230f2038c02b0dca1d44080807118cd04e61a880d903b20cd435f86e50fb61cb4158413586a201441cb8e9681d7021404780bd026a09c43958295049a012c004825f01d504d602580bd05f60bf412c8c6281d7168401580d90dca1f6c08183310ba103361cd8198811f0a540478ec51b2a021400480bd01b2097c67a8d751a160934179408f81e236540258287052a0a4c3348041166202a40558097011e2c0415f821912fd023627f86d48097365402582950e4211bc2c98ce1197e13c404280bd01b2097c04683e1199a010404d80a702f22682046c04b052a11bc66f8d95197e0d440428009005602f406c81d9110e1d44020808d1986014419a808b0151023602582951b2a11bc3908593075223e2025cd95011a2a7454f80bd0b420214004802b01b20764390825f197a0ae41a88d7519ba260c0a787df0fa626043fd869b0ea205e409c81350c021cac4ef82710b4e316c0b0865b009612543da854b0a1610a2046cd751b2a03340bc84ef017a1684004808504be03ac1c9808d02ee152465d8085001200ac05e80d903b203c41d48cb502be32cc04987fe81d702f42d08085001200ac390825f01d625a428e808c81d7097c0428721017a0024066817901d605dc2a48cbb09de02f42d08085001200ac06c81d901e232d41aa8093032a31146f38dcb061632dc21e8e3881d7168463a808d197632cc0bb83530a1e03ac3ed81a8811b16840158969152e02320bbc9df18a9023627785a10056092463387fb0c96191c3a8808d0ea503366ba8d9509de03342a48177017a16840428009005603640ec825f197603c465a835501260654622830b0fc606a63f28cb8832b0d540498e3a82ef13bc05e85a1010a002401581d904be0d444b4877d0fa61b94375839307361c043f085091cd217fc7128cd6819b13bc0428009005602f406c825f0722040c32786e50e5609c417d825918ad002611280090e4205dc02381b480131c8414a8085017a05dc11280090352011c12f85a10ca21fe40198341043203340bc87e100821d6452b8d69166500261128177008e021405e80d90e420a5412f81950ca206bc1a08008832b2d7c5b487f309e20652112c177008e02f43908085052a2db45aa8b5d044a2ce40d789a70681089614a872116da02140bb804716ba02f42d08b5504be0bf4138872f0e561bac3ed877d066203320d7c17913bd05de390817716aa0a541c98085050e0a4c5b3817f1b2a06ba0bbcd9502ee1c840dac0bd052a2d5c2d08085169200cc12f896916a105de042872102ee05e40bf89df04322cd20ccc033049105de0cc8393017a02143e98d950013194427780bd0e420214143825f04322cbc6ba81770011066604280bd0e420a546ca819902f2277c0d4c219167506665af84f10726036412f89a0812310340488410817b0a1c14a81510cd202f464081a918fa365463d83e5122902f614380bd1b2a06646478c8907be03c464641999b2a06641f183e501e232120ccc041033234dc643419987c203c464540bd852a19a41438151017a323c3288914817b0a1c14a81510cd2194c48a408d8fa626040da872b04e205841af85a101b207640198351017a0c042a4870100960b0c2858a148097012c0468334817b17ac19b811d01b2076401983510e7e1d0439e87330fd206643db89ff14da02f4285858b0a8a08942ba430f873628aa185c0d903b21cc4007835f00a20a8c68c8cb2860f0bec12c42f387362682004c1d906820e442d08009005617445ae8b5916b61ee410c8547165e133c288820b16550b7e06d86cc858719343f78a6c857313bc27a8cbc856313d406c85a11dc1092615c8cca83ff194c5ed40859b2a010469484d10526021414a846f0e4237c45e88bc1161e0ac40038bdf050e2e7458a8bb50b6e00bc27483690ea21d6c3a98d3f1a4e092436b87bd054607fc5c2804f19ca28ac56d807b0c0619020ffc20b03fe2e4c11182fd01261532158c295052602142378721000e2f7c58a8d95161e2f042748827075228145e442498e56349c7768249170a082c5c942598c2a35ca12ac0f11759)) (q (ReplayFast.packedGroup 6 0x208450f408381e600ac21580831bbe00ec25184a51416281c5008a030b3e02044ac89fd104227e2079c02b0856020c01d84a3094203cc5058a011406377432780810f06050c4fe40f380563654079810b005610ac6ca803b094612845128a311452377432780810f06288c0a1c79d159a05e424d410b805610ac1d9803b02862bb40858ae482870a1401884a3052a0b7c0bc81331d1d042e015842b008600ec04080891be22b52044c4a3011103ce015803b0946382c4f089c713b202260ba857e810710d40154059894e129458f402b80b200ec079802f005602241608df915ba0f7c041408981e60164017802b007e2bd415c8df115ad020e01d84f51aa61d5c3cf84a309420b0424b8653153d00ae0798059005e00ec085802b0586351c3bf81491bba00ec25384a301060b045768089089a2b741ef8e0f079a0ff453085430b29020e57a8ae50572022456b402b81e60164017803b09ea01ac38387510fbe354c1b58393072e13dc0a1814900562bd457882b901060ebc0ac8ad680570164079802f00d600ec16083df15f600ac56e808302b30084765414980762b1c1608ace828700ec51482c11461042e01d8a030582282a079c03b0946128455d8ab30c9e03cc3cc810a81e700ec55d8ab30c9e128c25080f302173b1424d40f395761e843f080f303620bca079c03b0efe377455786c115762acc0408aab00b227dc0798089154d03ce25384a500a23bc41be8383156e0e4c28484c50fca172414285ff1c4a286a02cc03b00b22aec55989d10102380c555408187c62c8202cc01700b22bd44ec8081140606c4514803505722b5c04d8143030a061c08581a881032bd401982b91c062b5a02cc03b00b200cc16089e1007600cc160808115f60efc02e8a4f01f213d41778a8301e62b3c15887670e22014c4b18a3081e70ec421d4081806e00ec01982c1002e09c456783bd00be0204099814902b605640da8a83004e09f414380d715da12ac079830080b300ec02c82fb060e00d418181b1141627141de872107ca0b344f8857f0f321e6c3028a011a8e1ef4738827313f203cc4fe430780760b041388a0b13c23afc56742fb80762bec17d80350581016602c8d75060700ec51889e5138e0b3401c8eb50f32017c50886c10562287a02cc03b006a0b04505805913c10c061ef8adc85f7281c0d88a2c85e7380450d42c189ea0b02166c3e51aad0b0e1cb82751ab2319a160c3e5103a355a15fc9d907ca2782149c09b01320a4a15cc2730ed6295a158c4a7094a296a14fc6c1104239dc56142959bd23772079c44d07f60e2c3b280f3097a000a149ca591c1e2aaa143cddd0b3e1dfc3ed898c81130ea4226808884e30e543f841df9ab20dea046c39506f500ee01d8b02807b1b043a88e54807700ec570827101e228ca01dc03d04e228cc01d8abf09e20f84139876d0eaa28ec0d88006807700ec1388d2d146500f601d827114660e4c0468aff04e228cc01e89e307360a1a01ec393007609c43bc8a32807709c45198ad1007600f457f839507322afc1db89e2807b09c46ba8a3280770a4c4f1803b076a077a01dc27114660a4c4f1803b0d821eec14a8a530a262bfc273803d0ece1b3c0fa85310446353214ac27114660a4c0a289e2807b0a4c4f18049007a077e0ef8abe807700ec25384a506fa0dec0248d6115fd077e14989e304e228cc25384a50362001c14a87510d820df41bd804903be2bfa14ac03309e20daa149c2711466129c252805106fa1d843b6829304e603c4570429384e228cc143cd95157d09d625384a500a20e5c1be427387c23182138c21b154504e62cc813884d735e426c8d7913ce094a0bbc1c31b3d039e00b840100be039a0a0c077037a1ea43d586f10dba05040c9817684c323d4611893281db39f4076409f9cfa027a12cce7d08f103de73e80f6821b39f408642559cfa0c0a03ace7d00e903d673e80f484a739f4468424d9cfa376a124ce7d1bad091673e85fc846b39f475042259cfa291a105ce7d15b107f673e854e83d739f459b41e39cfa2efa0ecce7d0c21075673e8972800739f4001409d9cfa02720e7ce7d08a506d673e8ade835f39f42d641a99cfa20020d1ce7d0c65039673e80e4833339f434c41958472289a0bbc1bd1bf905860fd823a82bf070c05c86fb184904d6096815105062e64584839b173504b6134826b000d048e740866881cf39f40e48dce81130fec04440a3881a062c20140859c46062203ec29f00120a7202dc07d16ea016c5d48bb5042e176c5c6407d846a016e02d8b0b00fa0514042407d80b62c2c042896300b62c2c042803b176601f41c983951b0e2eaa03ecb81176614440af805b1616021403e8721000e2e843028364810b016c5858bb516ea00dc44d80a280af144c02b803503aa13c41a888ab165a02146a287510ab6085c3608d270e021ebc1c08a41182e3834167824502461c9c40840a3842e2e32034c0371b0d016e1b0806b00b62dd40348393072e0e6c5d58bb3075e020c010813481071664096406980b62dd45da84f100d2082c5c681d71aea35dc06681db1766001c5d0825f0c0a020c3a987bd097e14cc2b084c5039d020e5da805b16ea282412a4069970201a405180831765028e02d8b75005e2ed418783e104a9020e5c0806900b62dd40358361005600841dd890280d3) (q (ReplayFast.packedGroup 6 0x224010407b88c21034087859b0b2e002c22d81ab05c62c142018a1704d501963a789c08033123c494400b88be01940ed8019015e015450986130c3a18640d986b5002e118c233801b0122062c0ea8729014608e45bd800b00f5028e0ed80150476130c517833d0ef6008c45f405580860ecc6f880a908be02540514019815e1ad42cc8019008610cc1d980a908be020c30f401983662954010870b00323a7c11d40198472166400c85d90366008452a80d500ca076c057845f08c6015200cca550d6a00640d9802080cb16642ee8065015e1ad400b857708c6117c20684670e52021c52a80a90032010c010406588c6117c35a80ab14aa0bb40578017081a062c394823b015204245bd80430c32184c0ea8ac10449015603280231299007605585970752015400d86af0476038400e844d089e10ec0cc85df06b6229c0d040e19c22038202ac0ab0d5e384400d859700c60ea4057823917e60d2c0ca8d7b086239e470b81a5114e0624369825304b20bd402a8427088a012c4fd839b11f1038670b820c815f006c046ca5508c6117c206840108b2372c03486b5021a0e3c26884d909b60d6401080ab011a02bc0d08305098d02be0108619059201f40ed833a811b186422c834b02d5020e34887290819020627984f70c9e04aa03dc1990c72089202fc03109ee1c3c37587070efe0a147178d43091a352202ec28b04aa095a02ccbe517d1014e2278244807b177c02986af1c2200f46bd8e7a807b014c3578e110522229c0d285b103c2385c057803d0bb2017411a81c905f2016202ec28b00b305841624053848200f62d881cb0d660d3c314828b1c3a096a01dce11041900060008266807300043d9403780021b22015c0010cf9006645181ea801708ec2c282f0800b01d43bd4001800200141d58515005613ec29d85990009000600280011bbe2a9c567800b143e038454589f901022b1a005c001158e0004015803d000200145678ddf154e0f9401584f90ea21dfc5928118800b00040158005001607b4553400b81ce00040028a1f159600dc1cd800b007227e40aa8018807300040028acb006e00ac046803c801700ac2168001000a2b2c01b80e7143e2b0c005808d1bf227e2002c005007600e401b802b00a6016453f8ae90ade10dc503405980a60ea4002803b007200dc253839b00ba002e1cd802f094e128c25280590fbe253c3a8875b0ea6351c3bf86d70f7a107c20e800d0016132c262807b07a6367416d8a7680bb0fec47d405995aa01745764053800a00ec01b80e7005628b4512808d086e279201dc02b010600ec2168aae8077020c55b803701ce286c276803914de00ec0158083021500ee13c813d020900e601b80e7005600e40418ab7143610dc4fb8005155e2c943c387110f4609fc5434019885e006201cc02b086e00e45788a07007610b4574403b806e00bc59287850eae3b5457d4039805610dc01b80050072023401d4039806e0e6c0738a2515da016410b8ad51d16297201bc0e7005600dc01c8721138e0afc21b89c509f21d443bf8b25085a275a01cc0010072273c0fb8a72807300dc01c84eb01ce017c4e380530e1e1d6415f84f880a700ac02980f280bf000401581f700be046621b89f880bf00e4073800103ee287c01581c70e0e1dfc592803d885a2b0a01cc001159607dc4ee403781ce0004015811908662a9c50d83bd00be00f401b803902b61dcc4fb8a6f0e22071c55b4119805610cc4e840818caa0202073cd770055023662f87de806f005c01e803705260494721846101ce1032044c3a106b10176504876b04e500f61d6805f099900ee01584a3094a1f7c3a88d270efe107c04480d713de05f415182af00750066275802f06d61d4c3de87570f3e1d443bf867b094606340cb8673094a12844a7825f0032107c20e800b01ae131475881190a6205e473986e10932086c54b40199522086c5764001805610b401e8083000200ac25184a1155e0e541cb8ae913ae0f045768a4505621d8c3b0879f0eda09cc56a801902f22b941f28498807b00040418005155e00ac01e8ad515da01646bb8a2480b30f84139876b115500f60008005013600f46aa89d6807b00040418005155e03c4512803d04e90016216802a8003020c002802b0216001459287870f021bb43af800107260eec1de805880030ac451e84a7094a023455b805d1de2143c09989d10706056c53c800114de09e450d408d805613ec0a4405d856228f42538ab71de201fc4e8403b9dda27a2002c0050ea21b043bf8b2500b9001625184a500762c9420f8005011903ce21b89c4811b03cc5058ed5140500ee3c0875f0076017604682b1005601740ac83c1086e27a20acca071d6a293202ec27501e6271201dc7810ebe0ac413a802b007601744ee89cb09f60eec0a4c6171b890176019803b0f021d7c15883bd029201745264149877a0ac402e8a4f1daa00ac13a82b113b20f0452441438b360662085c43713ed03ce21b802a80b30dec02c89dc81c30a5c01540898b5203847614083886600aa040c4a3094200cc27883e51abd00ee1ca81df055500ae0158ddf007612946ca842b01e6020c0448ae915da2b945128081136a2b5414f8706811300ec6ee87870e22042c0448e2115e1042e01d8a31136a2bea044c03b0b3e00ac25184a5011202045168a2312b2) (ReplayFast.packedGroup 6 0x42488912800301e40008937005e226441a8d8315f20cb447a88cd0bc2198a03cc8e5000224dc017889900f2244a000c02f1132244c2488af911ea0004496808d065a2334060c6351d11023641a8913005e226424881bb1bda00bc44c81910871000641a8913005e22642488af911ea058c00081b7016e0302000c02f1132058c41a891309222be447a81bb065a0c7446688e503d2066c42f88db023a0004060402f81ba24dc06d802f11ea023406c40dd805e34ea06cc93b065636dc2478912805f038449d891301b224dc2b181cb102620d424f81c501ba24b42c884b7054a15cc33b856b0ad21e943d387ab0f221dd436e83ef07da31cc1cd8d9d09d600bc1e58191016a1eec20d847081c3244c06c8937102a204c34f856501c20cbc18f88cd11ca066c46d80e505d60024164885f0382047429a80c70cf219dc2b585690f521eac09f87330f9616fc154858f054e20d42d0805f05fd0396070831f11ca0cbc466819b11b605bc489848f0aca1a7c06c81cb069e19fc6878e450486081449b8835047a200c6bf8573183a08b43d487a70cf20acc399871d0eea046c10e83ef055a0e6c1fa40e19226123c06c89371b5a20d2046cbf311ea09046b6808d11c903762488483113224b421888f51af61a5c46640db89620b2413080d9906a244c0e281cb047222dc05b8e070db21b7439187ab018e24ec24f892d090612d43388227040a081c6d088e4818f1a7c4e440c1847222da057c0af014e0902057c52f061224cc4cb80a4814f029403b852f03a20b2406786db0de2172c0ce40a590ba217c29788508147217441980771205027e35e843e8127363c740408d8a8200f42ea40838bea177473140818bc2045c03e407f81b2063a02fc1411cb5015645f8213146a016a024c055034e289c06682e700fe0d341a582b5056e0abc02481b505c208f42cb8599014a16240cc805f0726101c20583dd049a2954055804304022b4c0b8804b1532111428481691dfe109a02fc1b5034e02944fd82e700be1024193824d005a010c222405f85ce0ba4170842508d215e45cf86490cd2008c3bd895280ab0d2c15a82b302ce229c05540498456027c6364027802e137404c8185030e16040138c6d045a0392023c05b180609e41328bf6807300d476a40319baa3602016c8f90262214a012c91310a60c3447540198242243400c892e803f0ecc003400584be001413b4007886a02ac0d28043000e015412680a9039a07240418ab0800f0e8c2198047004a10ac21a835909ca00c41d3801f1a12001c670817f0091007e01c801f00be00b45be817f1865017e58a817f16cd00b601c8281003e00b41988e2e803f007c140828316f9007e00f8b7d162a028c0168e2e803f007c6198137164d007e06d801e809330e40038ce101b6093a01cccd9015e016a018c3a30856009401884551b96313409c8d0301822d940238c2f0866341421a8bd509ee1c1c6938eed054605cc1ac84d1071e031c22f8a1909aa20841ff84bb097a0914506866907122b4c6c84031874610541d18025008e10ac61781391a060e9c5b280e10866341421a8bd5136a1c3c375828506b2135c2728043011a00c404c8c6f042a334a018c0a702f2007c07f80d702660e1c0134025874e0e8c0238433085610d40188049004a001c61a882101c230ac1f883e308da3cac3b7879f10963052012c0310746010c0238039181e226c0124039904210ac018804907460d642728435008e0dc407083f100722c8c5bb8137181501261d18043008e226c5f78219181900e61f180dc80630e8c219842b086a04e41ac80e107e220842728047010200e4018805f0436016a018c82106b2139400380db0062333413f8c9a806300c406d81d30086151c2368f2b0ede1e1420f843d049601246d180930436226c62e403986e200e410d8cda80730d5c0e9859f0436016c5a88cc719ae2a5406d89b50a8e055c383870d0e02192c323877f0f72142c286842100721e2c35c8e7514fa2bca040c6690102086c66740818102086c66a40818102086c5a740818102086c668408181020a141408bae810300b432781e70e1a1ee42e884c10996086c5d78cc507c60204297899081bb193c2cf854708da3cac3b78d470f721e143cf87c50b92108c20e8497093a159c2f480dd037629ea070c3a302e61032060ce8309a23a1a05ec33f138502be609805f19a5028e02d865103fd02465d2809116e603bc04c8b8b04322e82048c21b1741022604482c91c9a166404887f503de008415e88491c62398a048c08904a20a3c14682c91c9a166403180411b2a35cc11d84d30afa0304263823715ce0af40fc85831cc6026c69985030b6e2c6c18b4089859206c40ed8d77053901ee43082dd11ed01a6356869f1311018e6be8d7b05922fcc424401d86e22dea008c46108ca103422d80110296056c0e4859b0b2e166452a824d00f601040318401021a0e3c00e8ae3142e364a031c5970b36119422d8a5500f6118420681c90022052c0da815502b6002c03482b30806285c031832307b603d40b582e3154101a600881a702aa07240c44011839211842cd859700160044232811108b610340d9835d1b6a2c146c5812700f600846e580690806242c135847515821c5c6d8407b808602f2034c9a502b90046232807b00d2116c0088dcb09a2)))) (q (q (ReplayFast.packedGroup 6 0x2a4c64c40f38c9e335a075c90111d222ec1948db680df01bc023406b89ee12a4386856504dd019641380eb01e601ac07a8065120103d6075899b01e601ac47488270e9e3002079cd4105a604a4164835d015503ae2308d40812302dc05c893c808f011c075809104fe09a45fa40ef8be6195a050c0a107b103b62b187d481c335bc28c80be81b7044403140d9813234c411d836f069a0662060c5ef025a05441418b98815f18740e8814e813f06f4716408580120be2021c01700860212038c07100b5013605c804c80a3385c0d1402f85c200ba015c09f1b9a014401540a3891e200a03cc69f091e1e4a015c6a106662ae453e83490bd213a475b850f0b821eec3de86c10e02188c3d785710055004600880aa80bf10540c58142807700ec4988833014624e403c80a3127200ec498805f11e626f4070405f906602bc01d8931014624e434f80c110ba017c48180db0002115c39a8922815f03640578897022e036c00080a3127200ec498883305aa23640cd88e3063e016c09e8064815f225c06d8001007624c441988cb01da072c05782c905b60b3c42e88d90222362c0358064815f028c49c88cb01b600042e3803b12621a7c41981c501de217402f8903139a02ba077c0db0002028c49c88cb0b8e20cc01d8931038a116c4e6892281db028c49c88cb065e00ec49888f301c33a3448840db8076036a03cc49300f1028e01d80a301b7118c20a40a38146036642e80c188ca00ec20a40a38076105405180af88ae248a051c0a314e220cc01d8931000207144e685bf0cd1028e12f803b000219140518415106600ec49889c10f521e2c0e2839308ae248c4e683110f2a29f42748c970f7e3ada051c833007624c400089c10f4e1bd4488800702660714031884d112e0304495806502c604f40c0403b8076001c488403b88c200ec22e80a28077118401d824110663b14230889708be115442e80fd0002248c0de89390d3607445a882c914ca19445b3409f837e11f476b4083803638da040c5e10c5d01ee00d8dfe8077117404340078156001c03d8bf301ce1acc191801f1c2e19a46148503017600ec291407b8156001c03d801b002a08ec120857d1c2e01f406c808100c6229c0d0808305e2174a041c1a3002e07ec0914081847609042be86af1c2e066431889850102045c6b1825d114e0abc0d0407b815600441204007815601ec2448083013e118422f86bd08ba000422a869b01b610fc1708895059202bc0b880070a0620bc42c88ff11aa194c4c340db8036118422e845508be00046ea869b105e216446388ff123e0b6c0de85c700ee299204fc0ab0106039c00c40838482002c055809f010601ec24780ed01b63a4c69e81ab05c5036e03d848f010603b44808001015600640b888f11062038405880ef039229d406d40ef92020004478830d10b5038607088f081db01ec2478083048223c441884070cda2462070ce151061027e055807b091e020c00c88f10d4220c40e188c9022a027c33a862108fe1f9c20b80e10cb20002070c92111e220c42338da510b61d1c08f8d20813f020c03d848f022a02ac00c88f10d4220c40e185650c7a045447888c9038608846f28a17050a064c4d6885a8107090422f800108c201ec20584550812027c0418beb1c56118405c8e15109e0fe4477409f904e23a433688fa8107102422a845f00021a6c230808310362094415882d037e2a041b9878f02761d343298344810710242308083109e19b442a40838812115422f80010d3606f403b808311da245c51b865314c9020e22a845f00021bbc18688ee80f702ac41b808308c2117c4308001013e23dc03d80e11272102c22a8409120e249c377891c81c3117c000846110c20c340af8907080a247204fc45f00021184430883708ba11544838927013e0b242e586ef0de624743f6840901c1020e05580190106039e0e5817100360622041c837126a23dc69d8939142e039c43088f705920b742cc82d705a2000404188ce81cf07143a240e581f23752070c2e51271037622f800081b7070c76b87470fd21e2c611846101b619bc06e83991bd6116c49040dd83863b5c3a586df019d036e61188d6812b16c40764089811231fc1418150811309a4349407d9b2a165c02080a9012a026c00b80ab14aa388c44d81db0012002c72681b11aee35cc11d81a109a2051410180a7011201f415d81cd11be25d2044c1db001206c402080a9012a02ac726889b034205146bb8a551ae613441018e410476029c04440d98d5e0402056c19b015902be0b880f4814307f405040a783ba041a046c461082900be076807c800302ac0468905000224cc230885f005e24dc41a8455081224941fc891a805f00044998461011a021c41a8001126603f42c4808d0a7e244c49d856508c2217c482802f014e01dc5b5402f805e0236000845d126500be046802f000224cc04680fd11321ac447a8325062a233447286371e25023647a893b065602ba017c8f5011a24dc000893301fa22646d9874b0dbe118442f802f106902be48288f5011a24dc3558001126624ec230885f037e345c3a487cb1226157c2c780af1069023600089331d8a226407e893b08c2217c47a8835038608a43a586df081600be2d980ce800300bc25880010be224ec44c883500f30a6c457819103061e9a000c02f1132) (q (ReplayFast.packedGroup 6 0x88c00a800d14423122011c0210032000c008800b05ee0a8c00f808515320be41c980390b1206844fd8059034e06b438980ad017a003200cc0ab01ce000c2058039003208e405580830396006c0d2809d00fa2e7a001c003033e0044005803108d2007c010818b081a0d2c04282f705f217ec533801b006e166c02f81e304a6100c1c280350aaa0112001c0310046000a012c8d30bed008e11c80ab00fa00e4073807b1cf200645cf400380420044018800b05ee000c234801b00fa007c0c5840d0156229c0c48025004619242908402804b0084005801101560bdc018840d00f6000c00f803907f6009201bc46914c610941fd8385007900c603e84bd006e1024005801f002200e4055801b114e00c40d28ad3009a08e4012c025017a140a026c01f002239e4022c445005a27ea01bc0210812002c00f8011000600dc17b8009047202ac00d8031034a01ec04e80e88043002c0558e4d003e0084032840b080e02ac11d806d014e01ac022803917d63a4c03484b9009a1ec44768347123901b6032806b08ca1f62035c01f0042295406a806a80cb02ac726801f0042166403e823b045601b40328023003e008411d822b015601f40a38d19014e1114699406d803e008411d822b00d701f42e940498bd229ec0c9804880cf07f4050405b89ea325a02bc69f0145014e0888dae804b0094414405180a60662027c135018200341cd8014806f002c01b404997e231ca01bc003006d005e00b863a807b005c23d4035802e138a013c4c70aa2083200acb5500d62c7401a803d04be02ac00a802700b60a141368b57167a34347908b4902de06245a88e37097a0f945e3402794aa01ac01389fa807b012401a8b5500d602ac20a80fd007a019a024c03900d600d45aa82cb007b27ec027804900d62d5458e85db1d162d245a683e1095100d6027800d00d62c742768393007a16242cd85970072101c1d48b4b0a1e00d429887c30e22292c5a485db13f500d60358b1d006a2d5c142806c806b097c5aa806b163a0144027800d035e2a842f28d650a022d345a483e1006a26ca01ec01b07260ea45a5801f169229540558b5500d62c74027800d16a20f9401e805716822ca422e8241047a147c208834d01ce094c5bd406b96aa01cc6ca806a80e703c45a683e11b2a2d22035cb49009e003427380cd168206c402d805100fa02ac0bc806b16ae18144d78561063501ae0d8805b008238c40f8825f00fe2cf2028c051019a01ac036c01b00b501ae58e89fb1a62176c5a4805116aa1864309861b03aa2d5c106828500d60c1459e405180161732027c5990e3202bc12040499696007c6a8403d80b609e43a1801f169100e662c80510c6e00f405581b3007201f426385d2807b02ac00d81a50cd200f40058e17009e178411c803700920b1a027c66918b218dc02884c7007a002c00b823b1af6024c01bc01105e9000e001840911f6022c00181d10592118401b8853005a20ec0de87f70db61bc46e68455131500de001846110a2209c045800303a20ba4164823908120a8c04881bd101e203400088b3010201b4039804f0db21ddc6b783f7078e0ce43918789017e146460b87091cae1c5401b80df0d8902060de80d30db61b6437887230eee37340704003810223a4008800b011a020c726846904721aec4fa81cb0b2e023c22688c30da601d400184010195023e09785fb13ea072c55e81cf114e012412c408d801624044498827002206ec045808d10fe27043d586dd1c0e08e4431408d8002283c3d586dd1c0e08e4459408b91d20206040808b1202209c04686a7068617fc0328176811b102405c88fa81170004040845f120102066118081068635f40324081811602040948c23059206cc1ae4081868602041a186b50bea308c16488750b323a92045c4b1068603aa040c0651845013e04880d080730b2403180db1b5d00ce2a0803d0cd100ae20a898f08be00e44be8aeb0066266401581b9114900ae22f899d007225f4230887d00ca03f44cf8817103200ac22a8994805706fc76b87470fd21e2c378874d005500e60198999015603f44cf898f00ce122400d8e3712ee0c7c66c4033882a117c019897d082a00e44cf80fd114a18d4046887d08aa26544ce80fb0102255a019c0390066267a01cc08d082a11544ca80ab08be00e4073897c807321f44ce869b023e0b74072808e806718d46c6400d801a007c65d400d8072003464c80cd18223374019874319ad00e60068c9919ba0334335400d803e32ec01c800d1aee337a01cc03919ba007c65d83e519ad00e600f8cbb0036016c3428c108067006c608805b084e09e464c8039188e0a1466f81e504be176c65d808b006500e615785ce806701741a58cd707ca00e43a88d270efe035c1118a4119823a2c664803316a6013c0fa81f3098a0a8c1318d6b19a1035e69880990986083c11f81d918b22a82045cda7045a150c26985570416054c0bd86451a9a0db2013c03f004d022611585af01b100ce39086851931003600680f102f63372006c1b100b600cc0208d4b0ea21d6c6a386ed01e203cc66e807d199233442a38089001a0f3c1e883f108d602ac02d803306c216fc0bc877d020631fc06b85bb1e0a115c32f8412801b00340458ece811316fc04440f38362016c6a587570f7213d42df8cdd01e6325c044c27d0112) (ReplayFast.packedGroup 5 0x1940e58d7b00f6003c18c850314aa006c021401d9036000400a8045038a031c247856500f21e9c05880b701721dd402f804d07da161c01d40158156000403f80210aca0064073803509121af403f806d080a1154001801f0366006c52a80c31c6e0922000c0ab0032000400a807f10c1005600e885a8003039c0368859003a216c24480010bfe158c202807300290006000801d08be216a00ec0170962004401e8857103600ac00e87890f4a370200ec81b0ac602ac1c9801d091e00a41e1807d0092118c4488dc10f4e1eac3ba803907d5012640d81c50092118c44840298192161c258806a803b158c71481c50d5235fc0768803186e30743d38193016602d401486790ad615a438e877500b60fbc1f684eb01060f0c00e844a807b12c422b802280770f0c0354039838a1aa436e87cb01a2033c2c780290a56307a00ac86b1a0d003e0078461104601a401e800f037a021402c8405000601dc01d88bd08be23340e88087002a0b2402b869b08aa00e45328651134d021600783f108ba00ba034c00f08ba2304007845f00ae157c034886b000e341a02bc00f00fe233a01dc3430031003e01d800f0ac62302007c00f000e2302007c8c11192015c0078822810301f4240400f8d5207146bf8c1d0ae6200c3d487a50f4e1ec470c86790cee15b42b58569186e1cec3c8871d0eea06440c980b3016a00a41f683ef06aa0e6c275805b010611c41e98da30ee61dc404086ff048e059400785aa8107392c70d83d280b7074c0eb821c801f13ac1cd835501061c4404087a3043a075c17e800f010a0f4c3b78d470f721d4402d8c6701c50216238841b0fb6016a041c7730fc60f4c02d847081031c6c38882090f46087202bc8c90ac2208c0e28081010635fc6d68c1d0ae603bc3d38e19063e15a4274871d0eea230402b807907de02cc014839b010a253c10e4085829a0822041c6450512039c1c6408191921c7c45e407f81fa02aa03ec01900f710c43598322805712c40114003800600aa01dc003007501ce00180a480db000c74d406b80060b62034c00315110196001887280bf000c433405980062592026c00311110116001888c807b000c43640398006259a01bc003108d00d6001888a8063000c43c402f8006103a011c00308290086001888e8033000c1204017800608f2008c411000706cc001400b83c600ba001c5990022002c0108019010a000c2058975000e005c0448b9e802f008400180ab0036002c008801905f20bdc04283a90046026401889a90d1219fc34585bd0bc6005a018c0230006102c00c8011001625d401080390a36159400f808515320e4c2c48e79017a))) (q (ReplayFast.packedGroup 4 0x1a2400e82e112f62a8403f8468803b00641a681af0b7e0b2400885ff00020144305801d000634ac3f686df10a223ec04f8826802b00442ff8001003207442348a5100360084263802b002a025426f81cb1d750096230802280230374011400b98a61032000c001004a006400582e100c200bc22e80010032002c01282e10021002e0008017046200a411980250016186417a846100d5002e014800100320d2c00b8231069a08cc0d780310016007c04480f713f600941738445005a1174035403185161972000c01900420314000402b8532011c00740018016044c055801b00e2174c4fd813d00a60002006c9fb00960e6c335800d18ee085451c401180c20042014c00b0032005c00d8021046608c4002c015069a0d2c002400b8362010400c80a90156025c5804005800a002c0074025803200941a6809b0156295428f80e70449009600b8231003200a42828d770ba6380c055801b004200944fd81cb00e20a6409e809505c60002014c0f1013602a401f8a55015600540d288a700320d341a5851f00ce0aca012c1cb003600840ed800f1c3a01ba010c01b1c6e02aa00ec01d0d1a009200ec1d10819005613b82a1001d00064298001003a008400a8045005212442418037010200d2014c001003a008400a80450156018c54d80330062) (q (ReplayFast.packedGroup 3 0x8403680030002314c270827a8007006400180110bfe21ac0058de1000a033400f800c8007000c00482ca800700240098015001e004400186a3120e0cbc2e3800711f639443e787c90f99001e0008c53040a23e4003821e802b00442ff801900021f1c0b68c3a801700442ff886b000200140e8800a802700244838827002217fc00c886b000600040028c53081a38cc42883d511f5002603f8022800b009401181ab000a0064117822d03a20d341a580091b2a02ec69a8d2f001e366403a804f0026134c1088e3700a9001600f8099045a06ac00a801b045e00442ff800100320d341a58021000a009c108805d0bce) (ReplayFast.packedGroup 0 0x19002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20150 : (runProg 6 (evenMask 217) (s20150,get4 s20150 0) p20150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h70 h84 h86 h88 h94 h102 h104 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z6147,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2010 104),Z7228,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3073⟩,⟨⟨(R Z189 u72 72),(R Z5024 u102 102),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1306,Z6484,Z1306,Z1306⟩,⟨(R Z2345 u110 110),(R (R Z7586 u94 94) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5273 u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1471,Z6708,Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R Z7839 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3464⟩,⟨⟨(R Z693 u6 6),(R Z5723 u102 102),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1789,(R Z7057 u94 94),Z1789,Z1789⟩,(R u127 Z2847 127),Z3699⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4747 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u22 (R Z1102 u6 6) 22) u24 24),Z6200,(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R u22 (R Z1102 u6 6) 22) u24 24)⟩,⟨(R Z2107 u42 42),(R Z7261 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3124⟩,⟨⟨(R u65 Z238 65),Z5114,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1340 u94 94),(R (R Z6528 u94 94) u118 118),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7648 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z530 15),(R (R Z5299 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1510,Z6755,Z1510,Z1510⟩,(R u113 Z2636 113),Z3534⟩,⟨⟨(R u79 Z745 79),(R Z5791 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),(R Z7107 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u49 Z2921 49),Z3747⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4866 u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),Z6260,(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨Z2204,Z7333,Z2204,Z2204⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5226 u20 20) u84 84) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,Z6572,Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R Z7702 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3318⟩,⟨⟨(R Z590 u44 44),Z5470,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6818 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2699 u84 84),Z3595⟩,⟨⟨(R u15 Z765 15),(R Z5938 u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z1864 108),(R Z7135 u118 118),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2966,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4936 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1289,(R Z6343 u118 118),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2281 106) 108),Z7450,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R (R Z3224 u110 110) u118 118)⟩,⟨⟨(R u1 Z426 1),(R (R Z5254 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1421,Z6627,Z1421,Z1421⟩,⟨(R u113 Z2539 113),(R (R Z7732 u94 94) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3399⟩,⟨⟨(R u15 Z621 15),Z5561,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z6854 u118 118),Z1712,Z1712⟩,(R u22 Z2768 22),Z3645⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6023 u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,Z7171,Z1930,Z1930⟩,(R u106 Z3010 106),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4198 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z6160,Z1049,Z1049⟩,⟨(R u104 Z2064 104),(R Z7238 u94 94),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z3094 u44 44)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5033,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1317,(R Z6496 u94 94),Z1317,Z1317⟩,⟨Z2356,(R Z7595 u118 118),Z2356,Z2356⟩,(R u127 Z3253 127)⟩,⟨⟨Z491,(R (R (R Z5277 u20 20) u84 84) u102 102),Z491,Z491⟩,⟨Z1493,Z6735,Z1493,Z1493⟩,⟨Z2594,(R (R Z7851 u110 110) u118 118),Z2594,Z2594⟩,Z3489⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5752,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1812,Z7069,Z1812,Z1812⟩,Z2859,Z3716⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4775 u20 20) u72 72) u84 84) u102 102),Z35,Z35⟩,⟨(R Z1154 u24 24),(R Z6219 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z7270 u118 118),Z2135,Z2135⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),(R Z5163 u102 102),(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102)⟩,⟨Z1364,Z6536,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7663 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z544 79),(R (R Z5303 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1514 22),(R Z6768 u94 94),(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2655,Z3542⟩,⟨⟨(R u79 Z749 79),(R Z5810 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z7118 u94 94),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u49 Z2932 49),Z3760⟩⟩,⟨⟨⟨Z88,(R (R Z4923 u20 20) u84 84),Z88,Z88⟩,⟨Z1257,(R Z6279 u110 110),Z1257,Z1257⟩,⟨(R Z2214 u44 44),(R (R Z7351 u94 94) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3184⟩,⟨⟨(R u79 Z346 79),(R (R Z5231 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R Z6588 u110 110),Z1394,Z1394⟩,⟨(R u49 Z2517 49),(R Z7709 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3325⟩,⟨⟨(R u108 Z600 108),Z5521,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1631 u24 24),(R Z6829 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2707 49),Z3617⟩,⟨⟨(R u79 Z785 79),Z5964,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1879,(R Z7143 u118 118),Z1879,Z1879⟩,(R Z2986 u42 42),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4969,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1294,(R Z6436 u110 110),Z1294,Z1294⟩,⟨(R u108 Z2293 108),(R Z7459 u118 118),(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R (R (R Z3228 u94 94) u110 110) u118 118)⟩,⟨⟨(R u65 Z440 65),(R (R Z5258 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z6663,Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R Z7755 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R u15 Z634 15),Z5577,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R Z6880 u110 110),Z1735,Z1735⟩,(R u63 Z2808 63),Z3654⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6107,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z7186 u118 118),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,(R u63 Z3024 63),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4231 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),Z6171,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z7245 u94 94),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,Z3101⟩,⟨⟨(R u1 Z212 1),Z5056,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1324,(R Z6511 u94 94),Z1324,Z1324⟩,⟨Z2363,(R Z7629 u110 110),Z2363,Z2363⟩,(R u127 Z3257 127)⟩,⟨⟨(R u106 Z498 106),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1497 u94 94),(R Z6744 u110 110),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u49 Z2598 49),Z3496⟩,⟨⟨(R u15 Z732 15),(R Z5760 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,(R Z7078 u110 110),Z1817,Z1817⟩,(R (R Z2883 u24 24) u40 40),Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4780 u20 20) u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1161 88),(R Z6227 u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2172 106),(R Z7287 u110 110),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3151 127)⟩,⟨⟨Z300,(R (R Z5208 u20 20) u84 84),Z300,Z300⟩,⟨Z1370,Z6548,Z1370,Z1370⟩,⟨Z2454,(R Z7685 u118 118),Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨Z562,(R (R Z5307 u20 20) u84 84),Z562,Z562⟩,⟨(R u22 Z1520 22),Z6784,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R Z2670 u20 20),Z3561⟩,⟨⟨(R u79 Z753 79),Z5824,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z1853 108),(R (R Z7124 u94 94) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u113 Z2947 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4927 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1264,(R Z6288 u118 118),Z1264,Z1264⟩,⟨(R u108 Z2224 108),(R Z7423 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3195⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R (R Z5236 u20 20) u84 84),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1400,Z6599,Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R Z7720 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨Z605,Z5541,Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6835 u94 94) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2739 113),Z3632⟩,⟨⟨(R u79 Z794 79),Z5991,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1896,(R Z7150 u118 118),Z1896,Z1896⟩,(R Z2990 u42 42),Z3829⟩⟩,⟨⟨⟨Z150,Z4992,Z150,Z150⟩,⟨Z1298,Z6456,Z1298,Z1298⟩,⟨Z2318,(R Z7483 u110 110),Z2318,Z2318⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5264 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1441 u84 84),(R Z6691 u110 110),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2547 49),(R Z7766 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨(R u79 Z648 79),Z5627,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z7040,Z1765,Z1765⟩,(R u63 Z2820 63),Z3668⟩,⟨⟨(R Z915 u86 86),Z6123,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1977,(R Z7198 u110 110),Z1977,Z1977⟩,(R u127 Z3049 127),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1085 22),(R Z6192 u94 94),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2095,Z7249,Z2095,Z2095⟩,(R u108 Z3113 108)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5071 u20 20) u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1335 u94 94),(R (R Z6520 u94 94) u110 110),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2370 u42 42),(R Z7640 u94 94),(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u127 Z3263 127)⟩,⟨⟨Z506,(R (R Z5288 u20 20) u84 84),Z506,Z506⟩,⟨(R u22 Z1505 22),Z6749,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u113 Z2632 113),Z3517⟩,⟨⟨(R u15 Z741 15),Z5780,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z7097,Z1828,Z1828⟩,(R u104 (R u88 Z2904 88) 104),Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4855 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1217 88),Z6248,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2182 106),(R Z7292 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5222 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1377,Z6560,Z1377,Z1377⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7693 u94 94) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨Z576,(R (R Z5311 u20 20) u84 84),Z576,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2694,Z3582⟩,⟨⟨(R u15 Z761 15),Z5868,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z1859 108),Z7128,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u113 Z2956 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4932 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1285,Z6311,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7441 u94 94),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3199⟩,⟨⟨(R u1 Z414 1),(R (R Z5244 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z6616 u110 110),Z1407,Z1407⟩,⟨(R u113 Z2530 113),(R (R (R Z7728 u94 94) u110 110) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3392⟩,⟨⟨(R u108 Z609 108),Z5550,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2750 u118 118),Z3639⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6015 u110 110),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R Z7167 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u106 Z3003 106),Z3837⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5009,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1302,Z6464,Z1302,Z1302⟩,⟨Z2341,(R Z7567 u94 94),Z2341,Z2341⟩,(R u63 Z3241 63)⟩,⟨⟨Z459,(R (R (R Z5268 u20 20) u84 84) u102 102),Z459,Z459⟩,⟨(R Z1446 u84 84),(R Z6700 u110 110),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2551 49),(R Z7794 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3456⟩,⟨⟨Z671,(R Z5678 u102 102),Z671,Z671⟩,⟨Z1783,(R Z7049 u110 110),Z1783,Z1783⟩,(R u127 Z2837 127),Z3682⟩,⟨⟨Z960,Z6135,Z960,Z960⟩,⟨(R Z2002 u40 40),(R Z7223 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3062 127),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z6155 u110 110),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,Z7229,Z2029,Z2029⟩,Z3082⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z5026 u102 102),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1307,(R Z6487 u118 118),Z1307,Z1307⟩,⟨Z2350,(R Z7587 u94 94),Z2350,Z2350⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z5274 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1490,(R Z6711 u118 118),Z1490,Z1490⟩,⟨(R u113 Z2576 113),(R Z7840 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3465⟩,⟨⟨(R Z695 u6 6),(R Z5724 u102 102),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1791,(R Z7064 u110 110),Z1791,Z1791⟩,(R u127 Z2849 127),Z3701⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4770 u20 20) u72 72) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z6203,Z1129,Z1129⟩,⟨(R Z2108 u42 42),Z7262,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z239 65),Z5138,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z6531 u94 94),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7649,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5300 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1511 22),Z6756,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2645,Z3536⟩,⟨⟨(R u79 Z746 79),(R Z5802 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 Z1846 108),(R Z7114 u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u49 Z2926 49),Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4873 u72 72) u102 102),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1235,Z6264,Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R Z7339 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3175⟩,⟨⟨(R u79 Z341 79),(R (R Z5227 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,Z6579,Z1390,Z1390⟩,⟨(R u49 Z2514 49),(R Z7704 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨Z593,Z5471,Z593,Z593⟩,⟨Z1606,Z6819,Z1606,Z1606⟩,Z2700,Z3596⟩,⟨⟨(R u15 Z766 15),Z5942,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z7136,Z1871,Z1871⟩,Z2969,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4956,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1290,(R Z6408 u94 94),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7451 u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨Z429,(R (R Z5255 u20 20) u84 84),Z429,Z429⟩,⟨Z1423,Z6628,Z1423,Z1423⟩,⟨(R u113 Z2540 113),Z7733,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3410⟩,⟨⟨(R u15 Z622 15),Z5562,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1725,(R Z6861 u118 118),Z1725,Z1725⟩,(R u22 Z2769 22),Z3647⟩,⟨⟨Z864,Z6027,Z864,Z864⟩,⟨Z1932,(R Z7172 u118 118),Z1932,Z1932⟩,(R u106 Z3011 106),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4199 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),(R Z6163 u118 118),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2073 104),(R Z7240 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R Z3095 u44 44)⟩,⟨⟨Z194,Z5048,Z194,Z194⟩,⟨Z1318,(R Z6499 u94 94),Z1318,Z1318⟩,⟨Z2357,(R Z7608 u110 110),Z2357,Z2357⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1494 u94 94),(R Z6737 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2595 49),(R Z7852 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3491⟩,⟨⟨(R u15 Z728 15),(R Z5755 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,Z7070,Z1813,Z1813⟩,Z2860,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4776 u20 20) u72 72) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1156 88),(R Z6220 u110 110),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7271,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102),(R Z5164 u102 102),(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102)⟩,⟨Z1366,Z6539,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7665 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5304 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1515 22),Z6769,(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2658,Z3553⟩,⟨⟨(R u79 Z750 79),(R Z5812 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1850 104),(R Z7119 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2935,Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4924 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1259,(R Z6280 u110 110),Z1259,Z1259⟩,⟨Z2215,(R Z7358 u110 110),Z2215,Z2215⟩,Z3188⟩,⟨⟨(R Z349 u72 72),(R (R Z5232 u20 20) u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1395,Z6591,Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R (R Z7710 u94 94) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u108 Z601 108),Z5531,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u88 Z1649 88),(R Z6830 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u49 Z2713 49),Z3618⟩,⟨⟨(R u79 Z787 79),Z5967,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1880,Z7144,Z1880,Z1880⟩,Z2987,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4970 u102 102),Z141,Z141⟩,⟨Z1295,Z6440,Z1295,Z1295⟩,⟨Z2295,(R Z7466 u118 118),Z2295,Z2295⟩,(R (R (R Z3229 u94 94) u110 110) u118 118)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5259 u20 20) u84 84) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1432,Z6664,Z1432,Z1432⟩,⟨(R u49 Z2544 49),(R Z7763 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨(R u79 Z645 79),Z5580,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),(R Z6881 u118 118),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u63 Z2811 63),Z3661⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6108,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z1947 u6 6) u40 40),Z7190,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,(R u63 Z3025 63),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4245 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z6172,Z1075,Z1075⟩,⟨(R u104 (R Z2081 u72 72) 104),(R (R Z7246 u94 94) u118 118),(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u1 Z213 1),(R (R Z5063 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1328,(R Z6512 u94 94),Z1328,Z1328⟩,⟨Z2364,(R Z7632 u118 118),Z2364,Z2364⟩,(R u127 Z3258 127)⟩,⟨⟨(R u106 Z501 106),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u22 Z1502 22),Z6745,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u49 Z2610 49),Z3498⟩,⟨⟨(R u15 Z735 15),Z5774,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,(R Z7080 u118 118),Z1818,Z1818⟩,(R (R Z2884 u24 24) u40 40),Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4781 u20 20) u72 72) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),Z6231,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z7288 u110 110) u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z5212 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1371,(R Z6555 u110 110),Z1371,Z1371⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7688 u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3294 127)⟩,⟨⟨Z565,(R (R Z5308 u20 20) u84 84),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6785,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2671 u20 20),Z3575⟩,⟨⟨(R u79 Z757 79),Z5828,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z7125 u94 94),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u113 Z2952 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4928 u20 20) u84 84) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1265,Z6291,Z1265,Z1265⟩,⟨Z2241,(R Z7432 u118 118),Z2241,Z2241⟩,Z3196⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5237 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,Z6600,Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R (R Z7721 u94 94) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3355⟩,⟨⟨(R u108 Z606 108),Z5546,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6836 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2743 113),Z3633⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5992,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z7151,Z1897,Z1897⟩,(R Z2991 u42 42),Z3830⟩⟩,⟨⟨⟨Z152,Z4999,Z152,Z152⟩,⟨Z1299,Z6459,Z1299,Z1299⟩,⟨Z2319,(R (R Z7484 u110 110) u118 118),Z2319,Z2319⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5265 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),(R Z6692 u110 110),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2548 49),Z7767,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),Z5652,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,Z7041,Z1770,Z1770⟩,(R u63 Z2826 63),Z3670⟩,⟨⟨(R Z938 u20 20),(R Z6126 u94 94),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1989,Z7199,Z1989,Z1989⟩,(R u127 Z3050 127),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4734 u20 20) u72 72) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1094 22),Z6195,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2102,(R Z7253 u110 110),Z2102,Z2102⟩,(R u108 Z3116 108)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5072 u20 20) u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1336 u94 94),(R Z6524 u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2371 u42 42),(R (R Z7641 u94 94) u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3265 63)⟩,⟨⟨Z512,(R (R Z5290 u20 20) u84 84),Z512,Z512⟩,⟨Z1507,Z6752,Z1507,Z1507⟩,(R u113 Z2633 113),Z3525⟩,⟨⟨(R u79 Z742 79),Z5784,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,Z7104,Z1834,Z1834⟩,(R u104 (R u88 Z2905 88) 104),Z3743⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4859 u72 72) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R Z6252 u94 94),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7296 u94 94),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z5223 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,(R Z6563 u118 118),Z1381,Z1381⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7694 u94 94),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R u127 Z3299 127)⟩,⟨⟨Z577,(R (R Z5312 u20 20) u84 84),Z577,Z577⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6792,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2696 u84 84),Z3589⟩,⟨⟨(R u15 Z762 15),Z5871,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z7129,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,(R u113 Z2958 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4933 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1286,Z6316,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z7442 u94 94) u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3201⟩,⟨⟨(R u1 Z415 1),(R (R Z5245 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z6620,Z1410,Z1410⟩,⟨(R u113 Z2531 113),(R (R Z7729 u94 94) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3394⟩,⟨⟨(R u108 Z611 108),(R Z5554 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6845,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u22 Z2757 22),Z3641⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6016 u110 110),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z7168 u110 110) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3006,Z3842⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5015,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1303,Z6472,Z1303,Z1303⟩,⟨(R Z2342 u110 110),(R Z7578 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3244 63)⟩,⟨⟨Z471,(R (R Z5269 u20 20) u84 84),Z471,Z471⟩,⟨Z1447,(R Z6703 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z7805,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3458⟩,⟨⟨Z678,(R Z5679 u102 102),Z678,Z678⟩,⟨Z1786,Z7050,Z1786,Z1786⟩,(R u127 Z2840 127),Z3683⟩,⟨⟨Z961,Z6136,Z961,Z961⟩,⟨(R u104 Z2004 104),Z7224,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3063 127),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z6156 u110 110),Z1023,Z1023⟩,⟨(R u104 Z2061 104),(R Z7236 u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3086⟩,⟨⟨(R Z191 u84 84),(R Z5027 u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1308,(R Z6488 u118 118),Z1308,Z1308⟩,⟨Z2351,Z7589,Z2351,Z2351⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z5275 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1491,(R Z6712 u118 118),Z1491,Z1491⟩,⟨(R u113 Z2577 113),(R Z7842 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3467⟩,⟨⟨(R u70 Z702 70),Z5746,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1808,(R Z7066 u118 118),Z1808,Z1808⟩,(R u127 Z2850 127),Z3703⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4773 u20 20) u72 72) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z6211,Z1148,Z1148⟩,⟨(R u106 Z2110 106),(R Z7268 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3126 63)⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z5154,(R (R (R u70 Z294 70) u72 72) u86 86),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨Z1343,(R Z6532 u94 94),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7650 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z539 79),(R (R Z5301 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1512,Z6761,Z1512,Z1512⟩,Z2647,Z3538⟩,⟨⟨(R u79 Z747 79),(R Z5807 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1847,(R Z7116 u118 118),Z1847,Z1847⟩,(R u49 Z2929 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4874 u72 72) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1239,Z6271,Z1239,Z1239⟩,⟨(R Z2211 u44 44),(R Z7343 u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3177⟩,⟨⟨(R u79 Z343 79),(R (R Z5229 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,Z6580,Z1392,Z1392⟩,⟨(R u49 Z2515 49),(R Z7706 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨(R u108 Z595 108),(R Z5475 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1629,(R Z6825 u110 110),Z1629,Z1629⟩,(R u49 Z2701 49),Z3613⟩,⟨⟨(R u15 Z767 15),Z5959,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R Z7141 u110 110),Z1873,Z1873⟩,Z2976,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4957 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,Z6416,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2283 106) 108),Z7452,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R (R Z3226 u94 94) u110 110)⟩,⟨⟨(R u65 Z434 65),(R (R Z5256 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R Z6659 u110 110),Z1424,Z1424⟩,⟨Z2541,(R Z7739 u118 118),Z2541,Z2541⟩,Z3412⟩,⟨⟨(R u15 Z630 15),Z5563,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1733 u42 42),(R Z6872 u118 118),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u22 Z2773 22),Z3649⟩,⟨⟨(R u22 Z881 22),Z6103,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1941,Z7173,Z1941,Z1941⟩,Z3013,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4213 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1071 u86 86),(R Z6164 u118 118),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z7242 u94 94),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u1 Z206 1),Z5051,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,(R Z6500 u94 94),Z1322,Z1322⟩,⟨Z2358,(R Z7610 u118 118),Z2358,Z2358⟩,(R u127 Z3255 127)⟩,⟨⟨Z496,(R (R (R Z5280 u20 20) u84 84) u102 102),Z496,Z496⟩,⟨(R Z1495 u94 94),Z6738,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u49 Z2596 49),Z3493⟩,⟨⟨(R u15 Z730 15),(R Z5756 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,(R Z7071 u94 94),Z1814,Z1814⟩,Z2870,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4778 u20 20) u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1158 88),Z6223,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7279 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z5186,(R (R (R u70 Z298 70) u86 86) u102 102),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1367,Z6540,Z1367,Z1367⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7682 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5305 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1517 22),(R Z6782 u94 94),(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2661,Z3559⟩,⟨⟨(R u79 Z751 79),(R Z5813 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1851 104),(R Z7120 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u113 Z2940 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4925 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1260,Z6283,Z1260,Z1260⟩,⟨(R u108 Z2217 108),(R Z7386 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3191⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z5233 u20 20) u84 84),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1397,Z6592,Z1397,Z1397⟩,⟨(R u49 Z2522 49),(R Z7711 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3327⟩,⟨⟨Z602,Z5532,Z602,Z602⟩,⟨(R u88 Z1650 88),(R Z6831 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2719 49),Z3619⟩,⟨⟨(R u79 Z788 79),Z5968,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,(R Z7148 u110 110),Z1892,Z1892⟩,(R Z2988 u42 42),Z3827⟩⟩,⟨⟨⟨Z146,Z4976,Z146,Z146⟩,⟨Z1296,(R Z6452 u94 94),Z1296,Z1296⟩,⟨Z2300,Z7467,Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5260 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,(R Z6667 u118 118),Z1433,Z1433⟩,⟨(R u49 Z2545 49),(R (R Z7764 u110 110) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨(R u79 Z646 79),Z5583,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u42 42),(R Z6883 u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u63 Z2814 63),Z3665⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6110,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1948 u6 6) u40 40),Z7192,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R u63 Z3037 63),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4247 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1081 22),Z6184,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),(R Z7247 u94 94),(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,Z3110⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1329,(R (R Z6517 u94 94) u110 110),Z1329,Z1329⟩,⟨Z2368,(R Z7633 u94 94),Z2368,Z2368⟩,(R u127 Z3259 127)⟩,⟨⟨Z502,(R (R (R Z5284 u20 20) u84 84) u102 102),Z502,Z502⟩,⟨Z1503,(R Z6746 u118 118),Z1503,Z1503⟩,(R u113 Z2623 113),Z3505⟩,⟨⟨(R u15 Z736 15),Z5776,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1821,Z7081,Z1821,Z1821⟩,(R (R Z2885 u24 24) u40 40),Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4782 u20 20) u72 72) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z6236,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7289 u110 110),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z5218 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,(R Z6556 u110 110),Z1375,Z1375⟩,⟨(R Z2477 u44 44),(R Z7689 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨Z567,(R (R Z5309 u20 20) u84 84),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6789 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2672 u20 20),Z3577⟩,⟨⟨(R u15 Z759 15),Z5853,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1856 104),(R (R Z7126 u94 94) u118 118),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 Z2953 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4929 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1282,Z6292,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7434 u94 94),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3197⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z5242 u20 20) u84 84),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1404,Z6607,Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z7722 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u108 Z607 108),Z5547,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6837 u94 94) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2744 113),Z3635⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5996,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R Z7161 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2995,Z3831⟩⟩,⟨⟨⟨Z154,(R Z5003 u102 102),Z154,Z154⟩,⟨Z1300,Z6460,Z1300,Z1300⟩,⟨Z2338,(R Z7485 u110 110),Z2338,Z2338⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5266 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1444 u84 84),(R (R Z6695 u110 110) u118 118),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2549 49),(R Z7768 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩,⟨⟨(R u79 Z659 79),(R Z5654 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1773,(R Z7042 u94 94),Z1773,Z1773⟩,Z2829,Z3672⟩,⟨⟨(R Z940 u20 20),(R Z6128 u94 94),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,Z7215,Z1990,Z1990⟩,(R u127 Z3051 127),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4740 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),Z6196,(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨(R Z2104 u42 42),Z7254,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z232 65),(R Z5106 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1337 u94 94),(R (R Z6525 u94 94) u118 118),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2373 u42 42),(R Z7642 u94 94),(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5291 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1508 22),(R Z6753 u94 94),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2634 113),Z3528⟩,⟨⟨(R u79 Z743 79),Z5786,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7105 u118 118),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z2912,Z3745⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4862 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z6255,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2189,(R Z7305 u118 118),Z2189,Z2189⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5224 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1382,(R Z6564 u118 118),Z1382,Z1382⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z7695 u94 94) u118 118),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R u127 Z3300 127)⟩,⟨⟨Z579,Z5465,Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6807 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2697 u84 84),Z3591⟩,⟨⟨(R u15 Z763 15),Z5890,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z7133 u110 110),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z2961,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4934 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1287,Z6327,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z7443 u94 94),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3202⟩,⟨⟨(R u1 Z421 1),(R (R Z5246 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,(R Z6623 u118 118),Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R (R Z7730 u94 94) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨Z612,(R Z5555 u102 102),Z612,Z612⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6846 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2761,Z3642⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6019,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z7169 u110 110),Z1923,Z1923⟩,(R u106 Z3007 106),Z3843⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5018,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1304,(R Z6480 u110 110),Z1304,Z1304⟩,⟨(R Z2343 u110 110),(R (R Z7584 u94 94) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z481 u42 42),(R (R Z5271 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1452,(R Z6704 u118 118),Z1452,Z1452⟩,⟨(R u113 Z2570 113),(R Z7812 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3460⟩,⟨⟨Z684,Z5714,Z684,Z684⟩,⟨Z1787,(R Z7051 u118 118),Z1787,Z1787⟩,(R u127 Z2841 127),Z3686⟩,⟨⟨(R Z964 u84 84),Z6139,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2006 104),Z7226,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3068,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4197 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1025 22),Z6159,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2062 104),Z7237,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z3092 u44 44)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z5028 u102 102),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1316,(R Z6495 u94 94),Z1316,Z1316⟩,⟨Z2352,(R Z7593 u110 110),Z2352,Z2352⟩,(R u127 Z3252 127)⟩,⟨⟨Z486,(R (R Z5276 u20 20) u84 84),Z486,Z486⟩,⟨Z1492,Z6733,Z1492,Z1492⟩,⟨(R Z2593 u118 118),(R (R Z7849 u110 110) u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3488⟩,⟨⟨(R u70 Z708 70),Z5749,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1809,Z7067,Z1809,Z1809⟩,(R u127 Z2852 127),Z3706⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4774 u20 20) u72 72) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),Z6212,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),Z7269,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z5156,(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1363,Z6535,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7658 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z543 79),(R (R Z5302 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1513,(R Z6762 u118 118),Z1513,Z1513⟩,Z2652,Z3540⟩,⟨⟨(R u79 Z748 79),(R Z5809 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1848,Z7117,Z1848,Z1848⟩,(R u49 Z2930 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4918,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z6272,Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R Z7350 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3182⟩,⟨⟨(R u79 Z344 79),(R (R Z5230 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R Z6587 u110 110),Z1393,Z1393⟩,⟨(R u49 Z2516 49),(R (R Z7708 u94 94) u110 110),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3324⟩,⟨⟨Z599,(R Z5479 u102 102),Z599,Z599⟩,⟨(R Z1630 u24 24),(R Z6827 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2706 49),Z3616⟩,⟨⟨(R u15 Z768 15),Z5963,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1875,Z7142,Z1875,Z1875⟩,Z2978,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4963,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1293,Z6428,Z1293,Z1293⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7458,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R (R (R Z3227 u94 94) u110 110) u118 118)⟩,⟨⟨(R u65 Z437 65),(R (R Z5257 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,(R Z6660 u110 110),Z1426,Z1426⟩,⟨(R u49 Z2542 49),Z7745,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3413⟩,⟨⟨(R u15 Z633 15),Z5574,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1734 u42 42),(R (R Z6879 u110 110) u118 118),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2774,Z3651⟩,⟨⟨(R Z888 u20 20),Z6104,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1945 u40 40),(R Z7177 u94 94),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3018,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4215 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),Z6168,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R (R Z7244 u94 94) u110 110),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u1 Z207 1),Z5055,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1323,(R Z6504 u94 94),Z1323,Z1323⟩,⟨Z2362,(R (R Z7628 u110 110) u118 118),Z2362,Z2362⟩,(R u127 Z3256 127)⟩,⟨⟨Z497,(R (R (R Z5281 u20 20) u84 84) u102 102),Z497,Z497⟩,⟨(R Z1496 u94 94),Z6739,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2597 49),Z3495⟩,⟨⟨(R u15 Z731 15),(R Z5758 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,Z7072,Z1815,Z1815⟩,(R (R Z2882 u24 24) u40 40),Z3724⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4779 u20 20) u72 72) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1159 88),Z6224,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7281 u118 118),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102),Z5188,(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102)⟩,⟨Z1369,Z6547,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7683 u110 110) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5306 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1518 22),Z6783,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2664,Z3560⟩,⟨⟨(R u79 Z752 79),(R Z5814 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z1852 108),(R Z7122 u94 94),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u113 Z2943 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4926 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1262,(R Z6287 u118 118),Z1262,Z1262⟩,⟨(R u108 Z2223 108),Z7422,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3194⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z5234 u20 20) u84 84),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1398,(R Z6595 u118 118),Z1398,Z1398⟩,⟨(R u49 Z2524 49),(R (R Z7719 u94 94) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u108 Z604 108),(R Z5533 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1655 u94 94),(R Z6833 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u113 Z2738 113),Z3620⟩,⟨⟨(R u79 Z790 79),Z5983,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1894,Z7149,Z1894,Z1894⟩,(R Z2989 u42 42),Z3828⟩⟩,⟨⟨⟨Z148,Z4981,Z148,Z148⟩,⟨Z1297,Z6455,Z1297,Z1297⟩,⟨Z2302,(R Z7477 u118 118),Z2302,Z2302⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5262 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1439,Z6672,Z1439,Z1439⟩,⟨(R u49 Z2546 49),(R Z7765 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3432⟩,⟨⟨(R u79 Z647 79),Z5611,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1761 u102 102),Z7038,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u63 Z2815 63),Z3666⟩,⟨⟨(R Z914 u84 84),Z6119,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1950 u6 6) u40 40),Z7196,(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u127 Z3045 127),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1083 22),Z6188,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2083,Z7248,Z2083,Z2083⟩,(R u108 Z3111 108)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5070 u20 20) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1334,(R (R Z6519 u94 94) u110 110),Z1334,Z1334⟩,⟨(R Z2369 u42 42),(R Z7635 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z504 106),(R (R Z5286 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1504,Z6747,Z1504,Z1504⟩,(R u113 Z2624 113),Z3506⟩,⟨⟨(R u15 Z739 15),Z5779,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1822,(R Z7096 u94 94),Z1822,Z1822⟩,(R u104 (R u88 Z2895 88) 104),Z3741⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z4783 u20 20) u72 72) u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1181,Z6244,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7290 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5220 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z6559,Z1376,Z1376⟩,⟨(R Z2478 u40 40),(R Z7691 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3297 127)⟩,⟨⟨Z568,(R (R Z5310 u20 20) u84 84),Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6790,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2673 u20 20),Z3578⟩,⟨⟨(R u15 Z760 15),Z5856,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1857 104),(R Z7127 u94 94),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2955 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4931 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1283,Z6304,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z7440 u94 94) u110 110),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3198⟩,⟨⟨Z406,(R (R Z5243 u20 20) u84 84),Z406,Z406⟩,⟨Z1406,(R Z6615 u110 110),Z1406,Z1406⟩,⟨(R u113 Z2529 113),(R (R Z7727 u94 94) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3359⟩,⟨⟨Z608,Z5548,Z608,Z608⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6838 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2745 113),Z3637⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6007,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z7162,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u106 Z2997 106),Z3832⟩⟩,⟨⟨⟨Z159,Z5008,Z159,Z159⟩,⟨Z1301,Z6463,Z1301,Z1301⟩,⟨Z2339,(R Z7486 u118 118),Z2339,Z2339⟩,(R u63 Z3238 63)⟩,⟨⟨Z455,(R (R Z5267 u20 20) u84 84),Z455,Z455⟩,⟨(R Z1445 u84 84),(R (R Z6696 u110 110) u118 118),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2550 49),(R (R Z7792 u110 110) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3455⟩,⟨⟨(R u79 Z660 79),Z5669,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1774,Z7045,Z1774,Z1774⟩,(R u127 Z2834 127),Z3680⟩,⟨⟨(R Z941 u20 20),Z6131,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),(R Z7216 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3056 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4741 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),Z6199,(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨(R Z2105 u42 42),(R Z7255 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3119⟩,⟨⟨(R u65 Z237 65),Z5111,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1339 u94 94),(R (R Z6527 u94 94) u118 118),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,Z7644,Z2401,Z2401⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z5298 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1509 22),Z6754,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2635 113),Z3531⟩,⟨⟨(R u79 Z744 79),Z5787,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1840 u40 40) u44 44),Z7106,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u49 Z2920 49),Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4865 u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z6256,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2203,(R Z7332 u94 94),Z2203,Z2203⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5225 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z6567,Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z7696 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R Z588 u44 44),Z5467,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6816 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2698 u84 84),Z3593⟩,⟨⟨(R u15 Z764 15),Z5918,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1863 104),Z7134,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2965,Z3797⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4935 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1288,(R Z6336 u110 110),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7444,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3203⟩,⟨⟨(R u1 Z424 1),(R (R Z5247 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1415 u20 20),(R Z6624 u118 118),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2534 113),(R Z7731 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨Z618,(R Z5558 u102 102),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6847,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2767,Z3644⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6020,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,(R Z7170 u118 118),Z1929,Z1929⟩,(R u106 Z3008 106),Z3847⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5019,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1305,Z6483,Z1305,Z1305⟩,⟨(R Z2344 u110 110),(R Z7585 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z482 u42 42),(R (R Z5272 u20 20) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1470,Z6707,Z1470,Z1470⟩,⟨(R u113 Z2571 113),Z7816,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3463⟩,⟨⟨Z690,Z5716,Z690,Z690⟩,⟨Z1788,Z7052,Z1788,Z1788⟩,(R u127 Z2846 127),Z3697⟩,⟨⟨(R Z965 u84 84),Z6140,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2009 104),(R Z7227 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3071,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20150 ok20150)
