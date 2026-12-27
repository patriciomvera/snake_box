import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 8559955859918876213260) (lf 57349)) (node (lf 794657) (lf 1135043458626453624) (lf 794657) (lf 794657)) (node (lf 1035945575865442498) (lf 105565330604086) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567))) (node (node (lf 92368171745412) (lf 3277145) (lf 990873288056438804) (lf 92368171745412)) (node (lf 57727649128457) (lf 138548129792016) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 8855392024062220468288) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 878307490117713936) (lf 91263223595046) (lf 88520417976457)) (node (lf 12550856883) (lf 954848888547278876) (lf 12550856883) (lf 12550856883)) (node (lf 5839151175) (lf 1117010363385823308) (lf 5839151175) (lf 5839151175)) (node (lf 9150697582724241866934) (lf 1004411581708681284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 1116999922454822970) (lf 891820483057057848) (lf 12550627467)) (node (lf 1548475) (lf 8265123222106065813544) (lf 1548475) (lf 1548475)) (node (lf 139103053766813) (lf 909801897895477256) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 127556167499880) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3391803) (lf 801717703244398604) (lf 1597575)) (node (lf 1368227) (lf 9150341744470226436112) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 1008906378532192310) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196226605860044900) (lf 1044940126843371540) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3514795) (lf 7748542319452104507412) (lf 1155085)) (node (lf 12550758539) (lf 9150566924451595370512) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069898670224) (lf 14630469708) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011731804368) (lf 122608700391472) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013707411) (lf 1135014318145765392) (lf 936842186350592042) (lf 12013707411)) (node (lf 31339772796951) (lf 9150593952646429409308) (lf 31339772796951) (lf 31339772796951)) (node (lf 794709) (lf 9150566958536455831630) (lf 794709) (lf 794709)) (node (lf 16846315739) (lf 107759388057668) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 13826023502) (lf 120953527566392) (lf 86322065875085)) (node (lf 516155) (lf 102266258800686) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 1004384090159480844) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 6936642379230459625480) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 8117477196528920117260) (lf 4630814725)) (node (lf 100617059377319) (lf 7822239221555506102288) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162629) (lf 123157785346106) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465768) (lf 107758515421220) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1140973579) (lf 3457393) (lf 3758489636) (lf 1140973579)) (node (lf 26941189316623) (lf 8855193845887406506012) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211795902611) (lf 136353669906516) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 1004410480989077554) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 1008898686447255592) (lf 1044938474622779440) (lf 14295408773)) (node (lf 66524816023607) (lf 9150404808059149271080) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 9150666042126304673878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 936859779543466058) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117414155484147122316) (lf 117653516156963) (lf 8117477227315245695044) (lf 8117414155484147122316)) (node (lf 140750441922720) (lf 11677564974) (lf 140750441922720) (lf 140750441922720)) (node (lf 942181) (lf 891789698409218060) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 8560036922513145774088) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 81367618945044) (lf 11208302727)) (node (lf 22542605918217) (lf 7600923328666862616592) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 123158187999296) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 127558314950692) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 115454224302116) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 105563585773596) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820741) (lf 138555109113976) (lf 6241820741) (lf 6241820741)) (node (lf 1876181) (lf 122609505796152) (lf 1876181) (lf 1876181))) (node (node (lf 270357) (lf 927841589735833654) (lf 990906273405468720) (lf 270357)) (node (lf 102816351084699) (lf 117659019165736) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 860278797419986952) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 1044957723055947856) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 963886881576763476) (lf 8117504252211544850506) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 8855392014166615818286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 81370236092436) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 7453367386077380771848) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 882782497342259212) (lf 155655)) (node (lf 10805813393) (lf 85771570872336) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 8855301946572114755638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 891794096455729172) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3473755) (lf 7453331363877431509012) (lf 5033271307)) (node (lf 15570641062) (lf 7896134284241535614992) (lf 15570641062) (lf 15570641062)) (node (lf 62127843418129) (lf 8855401031261475225664) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 1044940128051331110) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 927831143100301328) (lf 882796790993584166) (lf 720655664502898824)) (node (lf 16308986035) (lf 1116978477548535836) (lf 16308986035) (lf 16308986035)) (node (lf 135804116066455) (lf 1080987063388209228) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130793) (lf 936856487451033668) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 13087801408) (lf 990899676335603768) (lf 1286173)) (node (lf 16980091067) (lf 9298167911833444024360) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717661) (lf 945830694914506760) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 630578717038575624) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3277117) (lf 945832893065134092) (lf 1335443)) (node (lf 1315106069458231330) (lf 95667175669776) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1053962173196812426) (lf 9150539923744552026166) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13282196226605860028456) (lf 81371108990996) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 81000833945388945089052676) (lf 3260771) (lf 936830093601931284) (lf 81000833945388945089052676)) (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 63227757764691) (lf 16912449612) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011731804368) (lf 111063492804656) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 927831143905607708) (lf 103358120001584) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 6862972514117985091624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 8265105231896812109908) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1004417079401119814) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 14631329882) (lf 882808888305942588) (lf 88521223348365)) (node (lf 1564859) (lf 8264979110216524578862) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 747674510333100044) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 666607518889443336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 8560226075896518934540) (lf 10000375941)) (node (lf 127005875314855) (lf 9297978747454954586128) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 963872580610654266) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 111063492804644) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3252619) (lf 111055640854564) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 8264925057125391384604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092909203) (lf 131955757547606) (lf 133605092909203) (lf 133605092909203)) (node (lf 2040051) (lf 105015306715186) (lf 2040051) (lf 2040051))) (node (node (lf 188423) (lf 11678277678) (lf 936856480001851440) (lf 188423)) (node (lf 66524816023593) (lf 8264979106917989695528) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 9298276037806919712880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1044946177043005514) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 136352529055820) (lf 8560226106682844512324) (lf 778273)) (node (lf 614467) (lf 119858445107246) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 936825694683004940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 882780298319101960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 936830091722620948) (lf 11208417415)) (node (lf 57727649128487) (lf 8265006115321614434320) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813078204559) (lf 927847081589702720) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 122606686961702) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 3473791) (lf 936852081955274788) (lf 26939175837705)) (node (lf 62126769446953) (lf 9150449837458353291292) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330785989) (lf 1008919572671742028) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 120959097602104) (lf 8121147479) (lf 8121147479))) (node (node (lf 466953) (lf 1116992774085738550) (lf 115455969345584) (lf 466953)) (node (lf 9224227824150620029082) (lf 136350717116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 860285394489851912) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 1004423677276291154) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 8560280153176907939914) (lf 1564823)) (node (lf 1026937276495052932) (lf 8855446057362144362542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 7674755336560062316552) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 747674507715854348) (lf 1106053)) (node (lf 15100813457) (lf 9150287701274697891856) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918146) (lf 116560447045686) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 1004413777510744084) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3244381) (lf 8560136008302017871892) (lf 11476770955)) (node (lf 15570641032) (lf 9150512881256066826256) (lf 15570641032) (lf 15570641032)) (node (lf 132506252353743) (lf 9150593972437638709312) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991999184976) (lf 105014769352746) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936836693155233928) (lf 981891930814890000) (lf 7674692302657953431590) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 8855364982673246896156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 1135043453861691468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 1004418178778546244) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 1080971125838446656) (lf 108858899480632) (lf 51131384569877)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520860) (lf 1004423672310235144) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 7231754255613330292744) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7453367388276404027404) (lf 1409359877)) (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9150666024534118629430) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 105014769303588) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731940491) (lf 3211625) (lf 1044916484659019796) (lf 9731940491)) (node (lf 1540266) (lf 6862945485923151052828) (lf 1540266) (lf 1540266)) (node (lf 63228026183699) (lf 123159127523406) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896947) (lf 115461539381296) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 114354578456624) (lf 1220629)) (node (lf 135801968418983) (lf 8264925063722461151272) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 9298167936022699835476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553884) (lf 990900776048754758) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 103914386137229) (lf 16107462768) (lf 8117504244514963456060) (lf 103914386137229)) (node (lf 35738222010417) (lf 105564793733166) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709890896033) (lf 860285394758287372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 882780298319003656) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3342663) (lf 81367081975828) (lf 1105927)) (node (lf 6715398561535624495238) (lf 7822257235954015617040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625468941) (lf 9150593969139103825978) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 115461539381284) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3473785) (lf 127550328537124) (lf 9731956871)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 131956025983066) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582613) (lf 107758515421240) (lf 16980582613) (lf 16980582613))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 936857579513495600) (lf 12282159251)) (node (lf 33539064487979) (lf 7822284270745919422504) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 127558314950719) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 111057922941002) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 981897979403911246) (lf 8560280149878373056580) (lf 778255)) (node (lf 1663171) (lf 138550143057966) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 990896930777956364) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 74774038839304) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3293521) (lf 801722101290909716) (lf 1122313)) (node (lf 31339370061861) (lf 9664299024) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 1080969471202000960) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 860290894061338662) (lf 16175194347) (lf 16175194347))) (node (node (lf 82208726765350394861289480) (lf 878287698908119056) (lf 107759387836452) (lf 82208726765350394861289480)) (node (lf 11216124835161333678120) (lf 116558702215196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 117112149942421) (lf 981901273039798348) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 127558314950712) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 107214866579514) (lf 882803388063350834) (lf 6107144219)) (node (lf 35738222026781) (lf 1116985074618302504) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983244) (lf 122604673761288) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023647) (lf 115461539594322) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 1117012567442522202) (lf 1044949470007853136) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 9298239972726016966702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693605) (lf 122605479002132) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 936823496532164616) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 909804095509233676) (lf 1597573)) (node (lf 303139) (lf 756683907336044560) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 138550679928886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3408225) (lf 7748515297854340235284) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 8265105194513416765456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131956429430990) (lf 9298276011418640646208) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991730552880) (lf 105015306240048) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 8560226090190170095654) (lf 5570207763)) (node (lf 1548437) (lf 8043744272225569259548) (lf 1548437) (lf 1548437)) (node (lf 8120967255) (lf 8855401038958056620110) (lf 8120967255) (lf 8120967255)) (node (lf 16980599027) (lf 1044942878508122180) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 1135014321366990912) (lf 990906273405468728) (lf 85837127663781805736280084)) (node (lf 2072765) (lf 8855256906177794457646) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 105012488142856) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 630578721870413832) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 882782500026875916) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 9297942718657935556624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59929625469003) (lf 8855301948771138011194) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465828) (lf 6375800868) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537279629) (lf 3178861) (lf 909818389160312868) (lf 10537279629)) (node (lf 1540236) (lf 7822176177757792567324) (lf 1540236) (lf 1540236)) (node (lf 102158438020455122562727954) (lf 117661971955796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990867) (lf 12818677808) (lf 1990867) (lf 1990867))) (node (node (lf 10537312403) (lf 878307491728326696) (lf 7248216112) (lf 10537312403)) (node (lf 1107989974220062870) (lf 6863008542915004121128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733439131) (lf 9298140915524447191126) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050138345532) (lf 1044957722384859206) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 7453376426261984362564) (lf 6936696433977169445004)) (node (lf 96718788228421268019740704) (lf 8265006131814288850990) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564941984) (lf 860290892316508172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 74774038741000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3260747) (lf 882786895388770324) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 9150422809263519252496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806795) (lf 113262583201856) (lf 61028331806795) (lf 61028331806795)) (node (lf 1126030764498567338) (lf 120952655151140) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706443) (lf 3375485) (lf 107756703383588) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 9150404801462079504412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 136354475212896) (lf 5704933445) (lf 5704933445)) (node (lf 2040021) (lf 122608834625592) (lf 2040021) (lf 2040021))) (node (node (lf 14429905047) (lf 878304194132918326) (lf 990902974870536240) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 666607518017028104) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 990906280049344592) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 1080977173353726030) (lf 909835983628353606) (lf 1319055)) (node (lf 11953940565911115702338) (lf 1116988373153185838) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892547) (lf 1044957718492545036) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 990866690986672136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454789) (lf 3277139) (lf 882786895388934164) (lf 92918464454789)) (node (lf 57728185999397) (lf 119856431841296) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412365) (lf 8043708263219759530048) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 909832139229970470) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849055752) (lf 878301992559493136) (lf 990906273405468708) (lf 82209907429036952849055752)) (node (lf 63225610002451) (lf 131951865233436) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832803989) (lf 1135023662652096588) (lf 14832803989) (lf 14832803989)) (node (lf 16577880247) (lf 882808887433527356) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 909830483788398648) (lf 12550643867)) (node (lf 1423205656265465914) (lf 9150539916047970631720) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218715) (lf 891817738707189768) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 1044956066809110620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 1117015865977405536) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 837769591349788726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 105013293023252) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 666609714423037964) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 666609717912698892) (lf 90117)) (node (lf 4362346513) (lf 6420169578360718196752) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 864791189114060854) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 882786897200971796) (lf 7047274535) (lf 7047274535))) (node (node (lf 92368641532038) (lf 3359067) (lf 81371108671508) (lf 92368641532038)) (node (lf 57728185999369) (lf 1008885487811264528) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 9150539929242110165056) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 990896932522786854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697043081) (lf 10939924496) (lf 882796790993518630) (lf 114908697043081)) (node (lf 12282388627) (lf 963856087936237596) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1135024762163740748) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 909834889686761540) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 909834881834975288) (lf 14698111115)) (node (lf 12685107357) (lf 9298140890235679752232) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218709) (lf 1004413776705437704) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034801) (lf 127550597431391) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3440955) (lf 882782497342423052) (lf 1204363)) (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1080963973643862070) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282160193960349040680) (lf 1044916484390510612) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 15944059559947) (lf 3539297) (lf 8560199058696801173524) (lf 15944059559947)) (node (lf 15772115115) (lf 8855446040869469945872) (lf 15772115115) (lf 15772115115)) (node (lf 131956429430928) (lf 15033172044) (lf 131956429430928) (lf 131956429430928)) (node (lf 140753663541480) (lf 108864469516336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 10940022812) (lf 7674692304856976687146) (lf 14161191059)) (node (lf 30239992635415) (lf 9150666010240467468316) (lf 30239992635415) (lf 30239992635415)) (node (lf 991317) (lf 9298140911126400680014) (lf 991317) (lf 991317)) (node (lf 16846315707) (lf 122608700719172) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 14228414548) (lf 127550597431352) (lf 103914386186389)) (node (lf 516151) (lf 837765193303277614) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 105012755988492) (lf 1827035) (lf 1827035)) (node (lf 9482761497348356702400) (lf 7231790284410349322248) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 8560199054298754662412) (lf 9463472261)) (node (lf 96218610196615) (lf 8264961079325340647440) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388872717) (lf 131953878499386) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449384) (lf 108864469516324) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1140973575) (lf 3482023) (lf 103358119936036) (lf 1140973575)) (node (lf 25841409253391) (lf 9297915703657241051164) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410819158163) (lf 138552693194836) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 891817741525762098) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 1008913530189774888) (lf 103361341259824) (lf 954848892909928580)) (node (lf 3825655849) (lf 9297978760649094119464) (lf 3825655849) (lf 3825655849)) (node (lf 8191345281055680184474) (lf 9298239994716249522262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050813) (lf 1004418179181199434) (lf 17249050813) (lf 17249050813))) (node (node (lf 8117414157133615890572) (lf 123156241842252) (lf 8560199085085080240196) (lf 8117414157133615890572)) (node (lf 1597507) (lf 113261375242286) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 1004411577950584844) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 747672312182259720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 846758097833033748) (lf 13355786375)) (node (lf 57727112241189) (lf 7822284257551779889168) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 131954281152576) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 12818677796) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1187857) (lf 3359103) (lf 120952453529636) (lf 1187857)) (node (lf 62126769446959) (lf 864776895462899740) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820693) (lf 954876376337989708) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461781422292) (lf 115461539381304) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 3825377289) (lf 927848737836482614) (lf 1044949469739221040) (lf 3825377289)) (node (lf 138001260109995) (lf 119858042454056) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057741) (lf 1004393985495842824) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 114362027966544) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 1008922877850550356) (lf 8560226109981379395658) (lf 1564827)) (node (lf 125358554259650) (lf 8265105211006091182126) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990851) (lf 122605478903828) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 7674728314962298044424) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3162419) (lf 909804095509135372) (lf 286727)) (node (lf 12953329821) (lf 7600761199080276983824) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1004411578487455764) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3490139) (lf 7674692292762348781588) (lf 5033517067)) (node (lf 127554691580040) (lf 8043708236831480463376) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192721) (lf 9150548936441364922432) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 105014501408806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674566190327676371080) (lf 927848735286345744) (lf 936839987327336486) (lf 7674566190327676371080)) (node (lf 102816619585683) (lf 1134992876326453276) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951430) (lf 1117015860944044108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018089) (lf 936856481008582724) (lf 17249018089) (lf 17249018089))) (node (node (lf 15944730714125) (lf 927847087293972544) (lf 1044942872669356088) (lf 15944730714125)) (node (lf 1581245) (lf 9150666016837537234984) (lf 1581245) (lf 1581245)) (node (lf 1135030266232520916) (lf 1004418174752014344) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657969217) (lf 6124949611188743929864) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3350935) (lf 990868890009927692) (lf 1597587)) (node (lf 10773348921001831055364) (lf 783705505100316688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 9298113876334496874550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 122605479493652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 8117513229723985657876) (lf 9887797105876965343236)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 116562057658446) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663492304) (lf 111057050353712) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 107756703383600) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 7084333443002902364200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 8855401042256591503444) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 945864786217418822) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638229) (lf 15033720928) (lf 7674737350748855124028) (lf 103914654638229)) (node (lf 1564855) (lf 8855274920576303972398) (lf 1564855) (lf 1564855)) (node (lf 6510321745) (lf 1004393985764278284) (lf 6510321745) (lf 6510321745)) (node (lf 3260675) (lf 747672307484622856) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 936825695555420172) (lf 13221601413)) (node (lf 100617059360903) (lf 7084387473004291375120) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 1116994970222952506) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266891) (lf 111057050353700) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 3342711) (lf 114354578391076) (lf 5301723143)) (node (lf 91277957943849737030778894) (lf 8855220867485170778140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 136353804124246) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980533461) (lf 97863783407666) (lf 16980533461) (lf 16980533461))) (node (node (lf 450583) (lf 13087653934) (lf 990899676335603760) (lf 450583)) (node (lf 8120705081) (lf 9297996775047603634216) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 105012756471820) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 1044946171204460618) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 138551552344140) (lf 936856481880997956) (lf 221199)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 945860934504169484) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 936823494652854280) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 990873288056373268) (lf 13355901063)) (node (lf 31338833174537) (lf 8855301925681393827856) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 963875879145537600) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 1004400584578973734) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3506559) (lf 909834881834975268) (lf 44531361882121)) (node (lf 62125695639569) (lf 9298023790048298139676) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832804051) (lf 1117005965339246668) (lf 14832804051) (lf 14832804051)) (node (lf 8121147447) (lf 120952655151160) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450144256008) (lf 1116999922186387510) (lf 120953527566384) (lf 10330428900450144256008)) (node (lf 9224227824150619963546) (lf 138549740404776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 801715506838388744) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056415) (lf 1044950575089516626) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 1117010368419266646) (lf 990902975944425546) (lf 1826967)) (node (lf 1026937276495052932) (lf 9150593962542034059310) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 860280997248581652) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8560199052099731406856) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 8560036924712169029644) (lf 1138821)) (node (lf 15101075617) (lf 6420223621556246741008) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 123157516910646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 936830092729516052) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3277149) (lf 846758101054357524) (lf 13624254603)) (node (lf 1400875) (lf 9298086833846011674640) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 9298167925027583557696) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279995991999184944) (lf 882810541734133802) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936836693155217544) (lf 1008895936393117712) (lf 7674728331454972461094) (lf 936836693155217544)) (node (lf 12685041813) (lf 8043735265026314502172) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 7896161339924160348238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 990899682979577924) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 1116998271643877440) (lf 936859778536783928) (lf 51131384569869)) (node (lf 16980123837) (lf 819750794793762862) (lf 16980123837) (lf 16980123837)) (node (lf 1135028616763703452) (lf 1044940126038065160) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050849) (lf 7453115184498247565320) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 7674728317161321299980) (lf 2483101701)) (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688581) (lf 105565599039546) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789388457) (lf 12818186276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 3228009) (lf 91262686642212) (lf 10537246859)) (node (lf 1392780) (lf 7084306414808068325404) (lf 1392780) (lf 1392780)) (node (lf 102158438020456222141603906) (lf 131955220676686) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 122609640030256) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329093) (lf 1135014318951071772) (lf 115454224302128) (lf 1946329093)) (node (lf 855784546461073558) (lf 8855220874082240544808) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553852) (lf 1004423676470984774) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 121506572181645) (lf 16107044931) (lf 8560226102284798001212) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 864786791067549742) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345474209) (lf 801717705861644300) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326211) (lf 909801896485879816) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 801722100888141844) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 7896044212248988041232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114947084) (lf 9150666026733141884986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3539321) (lf 7248150564) (lf 11745239183)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 136354072559706) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072825) (lf 122608700391480) (lf 2072825) (lf 2072825))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 1044943972181000240) (lf 14429642899)) (node (lf 32439015923739) (lf 8265006128515753967656) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 860264503768612872) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 122609103372362) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 990899677409542212) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 963865983540887598) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 990868890211549196) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 882780298319167496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2751602697) (lf 3162451) (lf 7231925398996240449556) (lf 2751602697)) (node (lf 26940786647049) (lf 113259361976336) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 1116998268757835840) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 882810541465698342) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429028706310520840) (lf 783715955024183312) (lf 936859778536783908) (lf 82209907429028706310520840)) (node (lf 11216124826914795094032) (lf 117658213859356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916693) (lf 1008922871206674508) (lf 14295916693) (lf 14295916693)) (node (lf 16712130775) (lf 12818677816) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 7674692309255023198258) (lf 6107389979)) (node (lf 68723839311931) (lf 1134999473396219944) (lf 68723839311931) (lf 68723839311931)) (node (lf 105180088500219139439820828) (lf 860290892048072712) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023615) (lf 115455969452114) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 9298276001523035996206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6778560549) (lf 860285395295158292) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 1044909887589253128) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 936825693676109836) (lf 1138823)) (node (lf 319523) (lf 7600815242275805528080) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 954863182198439990) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 1004418175557320724) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3440993) (lf 8117450179329202356244) (lf 13624369291)) (node (lf 12550791339) (lf 8855401004873196158992) (lf 12550791339) (lf 12550791339)) (node (lf 123159329751184) (lf 13825065036) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279994892218925104) (lf 12818251824) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570453523) (lf 1116982327450206224) (lf 936842186350526506) (lf 5570453523)) (node (lf 12617924756) (lf 8265105201110486532124) (lf 12617924756) (lf 12617924756)) (node (lf 794711) (lf 9150548944137946316878) (lf 794711) (lf 794711)) (node (lf 16980599019) (lf 1044942872669577284) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 1335372) (lf 1044949469739221048) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9150404811357684154414) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 74774039224328) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 666607514057605128) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 7453376395475658784780) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 7084369458605781860368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132458688525) (lf 9150449853951027707962) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063144) (lf 105015977410596) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10537246853) (lf 3244397) (lf 936839987327189028) (lf 10537246853)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 119860995244116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990835) (lf 7248535600) (lf 1990835) (lf 1990835))) (node (node (lf 14295408787) (lf 11275624488) (lf 882808885621522480) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 8855446079352376918102) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498287898684) (lf 108864469827654) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8117288054694580748428) (lf 16913031292) (lf 7674737355146901635140) (lf 8117288054694580748428)) (node (lf 106115624304800) (lf 8855301942174068244526) (lf 106115624304800) (lf 106115624304800)) (node (lf 9445746397716005126304) (lf 882810539720867852) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326217) (lf 747672308155727880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 6936723450620822208532) (lf 4765048839)) (node (lf 1384489) (lf 9297996761853464100880) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 116561118134336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722712141) (lf 122610311200804) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3391869) (lf 108856349229092) (lf 11745222791)) (node (lf 35737416622121) (lf 102265050841116) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933397) (lf 138553498501216) (lf 5704933397) (lf 5704933397)) (node (lf 16980418773) (lf 111063492804664) (lf 16980418773) (lf 16980418773))) (node (node (lf 963870385950048390) (lf 864791194952532022) (lf 1044946171204288560) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 11274911784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 1004384089891045384) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 990906273606893648) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 7748569368537659473990) (lf 1564833)) (node (lf 11953868503918561476612) (lf 8265069182209072152622) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892515) (lf 105012756578316) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 1044909887320424456) (lf 3440925) (lf 3440925)))) (node (node (node (lf 756683911430455428) (lf 3293523) (lf 909808493555810324) (lf 756683911430455428)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 8265069192104676802624) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943791) (lf 1004413778718703654) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 837759150552727568) (lf 1044949469739221028) (lf 79724190736521)) (node (lf 63225878437907) (lf 136349911810076) (lf 63225878437907) (lf 63225878437907)) (node (lf 14295802005) (lf 981902372551442508) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 891816086688284732) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 936852081955274808) (lf 14698127515)) (node (lf 1423205656265465884) (lf 9298113868637915480104) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 123709890977949) (lf 891787499385962504) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 1044957723861254236) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 1135030264486920288) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 7822257256844736544822) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 81370236256276) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 6936642381429482881036) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 76969035464716) (lf 155653)) (node (lf 6509830161) (lf 6862891436130552741904) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 7822284278442500816950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 1004410478975811604) (lf 7986798663) (lf 7986798663))) (node (node (lf 92368641532036) (lf 3391835) (lf 7231970434992514236436) (lf 92368641532036)) (node (lf 128104447402121) (lf 1080943082922934288) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 9298113881832055013440) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 990883183862710310) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 13087408144) (lf 936839987327270950) (lf 114909770817677)) (node (lf 16308953267) (lf 981870486714155036) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1008926169741606988) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 909834883244310596) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698373275) (lf 12886237248) (lf 936856480001851448) (lf 14698373275)) (node (lf 16980091067) (lf 8855446054063609479208) (lf 16980091067) (lf 16980091067)) (node (lf 123709890928797) (lf 936823495659749384) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034785) (lf 127558314983528) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3506491) (lf 909804095509299212) (lf 1335435)) (node (lf 1466531) (lf 6862972500923845558288) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 1116992771199696950) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196222757368004648) (lf 1044957719029415956) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42333143932939) (lf 3162467) (lf 909808495837659156) (lf 42333143932939)) (node (lf 15771984011) (lf 9150593946049359642640) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 16107044940) (lf 1728595) (lf 1728595)) (node (lf 132507124957392) (lf 108858027065392) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013723795) (lf 13087506460) (lf 7674728333653995716650) (lf 12013723795)) (node (lf 65424633258023) (lf 9298239962830412316700) (lf 65424633258023) (lf 65424633258023)) (node (lf 991329) (lf 9150666037728258162766) (lf 991329) (lf 991329)) (node (lf 16846250203) (lf 909835982755938374) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 14228676692) (lf 7453367414664683094076) (lf 103914386186381)) (node (lf 516143) (lf 7822257252446690033710) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 76972189581324) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 909804097791148044) (lf 10000343173)) (node (lf 127005338443943) (lf 8855256889685120040976) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625501773) (lf 136351925076026) (lf 59929625501773) (lf 59929625501773)) (node (lf 1925227) (lf 108858027065380) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3506545) (lf 107756703318052) (lf 3154255887)) (node (lf 91277957943850287122169894) (lf 7084333436405832597532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605361377491) (lf 119861129461846) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 891810589130145842) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1080971124227833896) (lf 891820483057057840) (lf 1237015)) (node (lf 8120639543) (lf 7084387486198430908456) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 9150666047623862812768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 990902975072010314) (lf 16980353213) (lf 16980353213))) (node (node (lf 270363) (lf 123158389325900) (lf 909834884116725828) (lf 270363)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 74770549178376) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 882786895388868628) (lf 11208351879)) (node (lf 31339370061863) (lf 7896071233846752313360) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 136352327729216) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590604) (lf 7248535588) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175854093) (lf 3383707) (lf 127550328602660) (lf 26939175854093)) (node (lf 62125695688721) (lf 8265006121918684200988) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 963883575726948428) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 115455096930360) (lf 2023543) (lf 2023543))) (node (node (lf 172041) (lf 1008906383028650038) (lf 114356457701424) (lf 172041)) (node (lf 7010609527555859234970) (lf 123156577386536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555702301) (lf 860280996443275272) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 114356457824336) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 1117009268907638868) (lf 936859780415881290) (lf 1826971)) (node (lf 116561454579844) (lf 8855401021365870575662) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990819) (lf 860278798225293332) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 8560172030501967134728) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 936825693676011532) (lf 155659)) (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 9298023804341949300790) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 909832138022010900) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3539291) (lf 7748479269057321205780) (lf 9597722763)) (node (lf 127554691580040) (lf 8265069165716397735952) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396716473473078771788) (lf 9298122889031309770816) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722499121) (lf 91266713640998) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936828446616682632) (lf 954870333050617872) (lf 1044926379994841126) (lf 936828446616682632)) (node (lf 133602945163411) (lf 7896134290838605381660) (lf 133602945163411) (lf 133602945163411)) (node (lf 999917328870719638) (lf 1117024657037197388) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477928) (lf 945863686705791044) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 33537050976269) (lf 1008911880586788928) (lf 107759387836472) (lf 33537050976269)) (node (lf 12953559197) (lf 6863008546213539004462) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 990896930509520904) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657838145) (lf 630578717843881992) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 1044912086343680012) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 7600842263873569800208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921925) (lf 8265105215404137693238) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404841) (lf 105014500835364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797112474035109892) (lf 3342691) (lf 945837292856688660) (lf 9887797112474035109892)) (node (lf 12684976269) (lf 9298275985030361579536) (lf 12684976269) (lf 12684976269)) (node (lf 63228026216531) (lf 117661569302606) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 122609103093808) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 108856349229104) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 95668786282536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 9298122900026426048596) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 945864779774967878) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 15033983072) (lf 7674755365147364638780) (lf 103914654638221)) (node (lf 1564847) (lf 9150422825756193669166) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 860280996711710732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 74770012209160) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 8560280119092047478796) (lf 13221666949)) (node (lf 127005875364007) (lf 102264245534736) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 8265105217603160948794) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 122609103093796) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3424633) (lf 115454224236580) (lf 5301985295)) (node (lf 96218744414351) (lf 9150368772665060474908) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 138552827412566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072819) (lf 122607492759602) (lf 2072819) (lf 2072819))) (node (node (lf 712727) (lf 1008913530592428078) (lf 1044942872669356080) (lf 712727)) (node (lf 8120639529) (lf 105564391079976) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817037) (lf 122605479125012) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 1044957722653294666) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 954876381639639118) (lf 8117513256112264724548) (lf 778267)) (node (lf 1614019) (lf 131953073193006) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 945832893937762316) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 990866690986606600) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 1044916484390125588) (lf 13356032135)) (node (lf 57728185999399) (lf 9150449830861283524624) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 981890277923455040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960495) (lf 105014500982822) (lf 7449960495) (lf 7449960495))) (node (node (lf 44533509398541) (lf 3539327) (lf 936856480001851428) (lf 44533509398541)) (node (lf 62126769446929) (lf 10469605404) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785941) (lf 1135020364117164108) (lf 121510330785941) (lf 121510330785941)) (node (lf 113038991888536552793096246) (lf 127556167467064) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 127550597431344) (lf 1269787)) (node (lf 9224227823600260169882) (lf 927833887450169384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 105012487716872) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 1044950569250971730) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 1135024766928781398) (lf 1044946171472969802) (lf 1564815)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 105013292957716) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 909801898767892488) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 76969572433932) (lf 1204357)) (node (lf 1008911880453062800) (lf 7084306408210998558736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 131953610063926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 1004417076045676564) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3318163) (lf 7453367392674450538516) (lf 11476787339)) (node (lf 32438747488267) (lf 7896161305839299887120) (lf 32438747488267) (lf 32438747488267)) (node (lf 132505178595473) (lf 9150666030031676768320) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225344864161882050265136) (lf 882798991828877354) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 8560172046994641551398) (lf 1204243)) (node (lf 1548467) (lf 8265096193911231774748) (lf 1548467) (lf 1548467)) (node (lf 6510272597) (lf 8265096221399022469198) (lf 6510272597) (lf 6510272597)) (node (lf 8255332443) (lf 990899676537126980) (lf 8255332443) (lf 8255332443))) (node (node (lf 85835946946058649289785356) (lf 1116999922857476160) (lf 1044946171204288568) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 7822239238048180518958) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232471708) (lf 1044909887320743944) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050817) (lf 7674476113383164837896) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 8117450174931155845132) (lf 4630585349)) (node (lf 30239724199943) (lf 8855220860888101011472) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710789) (lf 864793388137316410) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 105015306240036) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321394720901) (lf 3309929) (lf 91263223513124) (lf 86321394720901)) (node (lf 12617859212) (lf 92369446043676) (lf 12617859212) (lf 12617859212)) (node (lf 102157552558725185994768402) (lf 136353267253326) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023667) (lf 120959097602096) (lf 2023667) (lf 2023667))) (node (node (lf 5704491029) (lf 878297596123529256) (lf 120952453529648) (lf 5704491029)) (node (lf 1107989974220161190) (lf 9150368779262130241576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439179) (lf 8855419057754612645974) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227422780) (lf 1044943978019749958) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730837) (lf 16107724912) (lf 936852083834486844) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 7822284274044454305838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564942032) (lf 105012756152332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211529) (lf 936823494652755976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 81367618846740) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 8264979093723850162192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 122609640030244) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3187075) (lf 97860293378084) (lf 13892722831)) (node (lf 1071961176664260750) (lf 819740899189112860) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 138553095848026) (lf 1744981) (lf 1744981)) (node (lf 16711983317) (lf 108864469516344) (lf 16711983317) (lf 16711983317))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 108858899480624) (lf 12282159239)) (node (lf 67623924949035) (lf 8855301938875533361192) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 630578720997998600) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 945870277333106768) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1044942872938086468) (lf 1319067)) (node (lf 1613893) (lf 1008901980485681198) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1044940126306500620) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 909801896486043656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061023700435124228) (lf 3195219) (lf 7748434233061047418900) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 116557896908816) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 1135012667535753280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 882796792805621798) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072140) (lf 878297594512916496) (lf 1044946171204288548) (lf 82209907429036952849072140)) (node (lf 11216124835161333628944) (lf 119857237147676) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14832804037) (lf 1080980466318344268) (lf 14832804037) (lf 14832804037)) (node (lf 16712130743) (lf 14966161464) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 927848738104918074) (lf 7748515314347014651954) (lf 10537361555)) (node (lf 68723570860061) (lf 8265069178910537269288) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983196) (lf 882810539452432392) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958111) (lf 122609640243282) (lf 1958111) (lf 1958111))) (node (node (lf 270365) (lf 1080987066810892384) (lf 270365) (lf 270365)) (node (lf 12027736546106338197510) (lf 7084387493895012302902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908965) (lf 801722103908155412) (lf 1908965) (lf 1908965)) (node (lf 3309861) (lf 666609713080860684) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 990868890009862156) (lf 1204359)) (node (lf 352291) (lf 8264898028930557345808) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 963870381587398710) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454227497) (lf 990873288258060308) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624500363) (lf 3473761) (lf 8560172037099036901396) (lf 13624500363)) (node (lf 11745452171) (lf 9150548910053085855760) (lf 11745452171) (lf 11745452171)) (node (lf 131955422773392) (lf 14227767372) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192074449) (lf 107764957872176) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 1116999919636250640) (lf 882798990016839722) (lf 10134659219)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 991319) (lf 9298122896727891165262) (lf 991319) (lf 991319)) (node (lf 16980599003) (lf 1044957722250641476) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 1597516) (lf 114356457701432) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 9297978763947629002798) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 860268902083624972) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 666607514862911496) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 7674755338759085572108) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 100065222246416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 9298023806540972556346) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110461608) (lf 103360468844580) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 702640716170477700) (lf 3285391) (lf 1044926379994693668) (lf 702640716170477700)) (node (lf 26941189349415) (lf 8043537106642709839900) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 123159530176596) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 13087604776) (lf 909830483788398640) (lf 10537312389)) (node (lf 35737953558569) (lf 100066832859176) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733373595) (lf 9150593984532266614870) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599005) (lf 108858899685446) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117414157133615939732) (lf 113262784528460) (lf 7674755369545411149892) (lf 8117414157133615939732)) (node (lf 140750441922748) (lf 9150449847353957941294) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564843680) (lf 882782499154460684) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178765) (lf 747672308692598792) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 6936741465019331723284) (lf 9597689991)) (node (lf 26940786663461) (lf 105562780467216) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 117660629778496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 127556167467044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3416479) (lf 111055640920100) (lf 13892706439)) (node (lf 26941189333009) (lf 837755297698627612) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995625029) (lf 136355548954736) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072805) (lf 111057050353720) (lf 2072805) (lf 2072805))) (node (node (lf 188437) (lf 878307492667850806) (lf 111057922768944) (lf 188437)) (node (lf 103916399648939) (lf 113260972589096) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767885) (lf 105012487553032) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105595) (lf 1044949475577888848) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 1135020366734786638) (lf 8117504250012521594950) (lf 1826977)) (node (lf 11953940561512599404548) (lf 9150512897748741242926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 76973062479884) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 74774038904840) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79174032212100) (lf 3342675) (lf 936830091722686484) (lf 79174032212100)) (node (lf 31339370061833) (lf 131951059927056) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523155985) (lf 9150512907644345892928) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 936853736994242598) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 878304191582781456) (lf 114356457701412) (lf 114908697059469)) (node (lf 11289920813158002606098) (lf 138548935098396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 990909030104334484) (lf 1008923970718318668) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 891820491177246788) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 945859281344233528) (lf 12550627475)) (node (lf 12953559227) (lf 8265105207707556298792) (lf 12953559227) (lf 12953559227)) (node (lf 139103053766869) (lf 1004411577682149384) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 120953527591004) (lf 8658067569) (lf 8658067569))) (node (node (lf 270353) (lf 1117024662070427760) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 8855274924974350483510) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449944167) (lf 860290892853379092) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 76969572335628) (lf 90119)) (node (lf 6510092321) (lf 7084252365015470014480) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 891817739512496148) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3440987) (lf 7305757411287486660628) (lf 1138699)) (node (lf 11342758024) (lf 1116971880478769168) (lf 11342758024) (lf 11342758024)) (node (lf 53331750395921) (lf 8265105220901695832128) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 1004423674323501094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 107212048007184) (lf 1044926379994775590) (lf 114909770817673)) (node (lf 12550824083) (lf 1080949679992700956) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1135026961187029068) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 1004413780731969604) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 12885450816) (lf 945863679390810168) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9150593959243499175976) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218653) (lf 945860934235734024) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 5460866824533992112136) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3522875) (lf 936825693676175372) (lf 1597579)) (node (lf 1315073083908046852) (lf 7084333429808762830864) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1053955576127045770) (lf 1135007169977614390) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196226605860044840) (lf 105013293449236) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 42333143965709) (lf 3195235) (lf 8560226080294565445652) (lf 42333143965709)) (node (lf 102816082649227) (lf 9298167898639304491024) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 16643981388) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541456) (lf 122608834625584) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161207443) (lf 107212853313564) (lf 936846584397054000) (lf 14161207443)) (node (lf 65424633258007) (lf 9298275991627431346204) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248956272724) (lf 8043744303011894837332) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250171) (lf 936857580520210502) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 14362894422) (lf 7674728343549600366652) (lf 121506572230797)) (node (lf 1581247) (lf 7896044228741662457902) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 8117233999950018412552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 8117504218126684389388) (lf 13221568645)) (node (lf 100616656707719) (lf 9150404794865009737744) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140365) (lf 138550948364346) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742795) (lf 122608834625572) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3539313) (lf 108856349163556) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 95667980976156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953375891) (lf 123159664394326) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712098005) (lf 1044940128856637490) (lf 16712098005) (lf 16712098005))) (node (node (lf 188435) (lf 878307492130979886) (lf 909834881834975280) (lf 188435)) (node (lf 4362543145) (lf 102265856147496) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029609626) (lf 9298276029010826690656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 1004423676739420234) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270351) (lf 131954482479180) (lf 8117504248913009967172) (lf 270351)) (node (lf 581699) (lf 117659421818926) (lf 581699) (lf 581699)) (node (lf 942187) (lf 909804096918732812) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 846751500763267080) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 909808493555744788) (lf 13355835527)) (node (lf 26940786663433) (lf 8043645186436697161744) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717255) (lf 138551351017536) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 105014500917286) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 3408255) (lf 7248216100) (lf 26939175854089)) (node (lf 35737416572945) (lf 8855301932278463594524) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 981897974504865868) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 122609640030264) (lf 8121147507) (lf 8121147507))) (node (node (lf 466965) (lf 1008913531129298998) (lf 1044950569250865200) (lf 466965)) (node (lf 9224227824150620029098) (lf 131952670539816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 105012487651336) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 990907373118521426) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 1008923975214694486) (lf 945866979670638666) (lf 1237135)) (node (lf 125357547602052) (lf 9150548926545760272430) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 747678908379611156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 882780301003620360) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 76973061996556) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 8855139796094808195088) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 12214435894) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 909808494965243924) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3178845) (lf 8117414150532183326740) (lf 10403029131)) (node (lf 127554691580040) (lf 8855364976076177129488) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396644407632502292496) (lf 8855446067257749012544) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129454063665) (lf 122606687453222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233932) (lf 963877532305375248) (lf 91266713321510) (lf 936836693155233932)) (node (lf 133603213598867) (lf 8043708243428550230044) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951382) (lf 1135039055815114828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 945863680263340100) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 936857579513495608) (lf 51129237020685)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976811344028) (lf 990866691188293640) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 630578718380752904) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3408193) (lf 76973062160396) (lf 872488965)) (node (lf 1315106069256880132) (lf 7822203192758487072784) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928820162635) (lf 9150593966940080570422) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835915945) (lf 122606686879780) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 86321394720907) (lf 3178857) (lf 990873289130475540) (lf 86321394720907)) (node (lf 12617859212) (lf 6420223628153316507676) (lf 12617859212) (lf 12617859212)) (node (lf 50033618214931) (lf 119860592590926) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 114355585286192) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 111055640920112) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 783718699239850024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 8265123246295321624660) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68726792364093) (lf 1004418178912763974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 16107044899) (lf 909830486070214716) (lf 121506840682637)) (node (lf 1581121) (lf 9297996778346138517550) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 105012756086796) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293443) (lf 74770549080072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882786900221427845) (lf 3293511) (lf 990868891083964428) (lf 882786900221427845)) (node (lf 127005875298439) (lf 7600896307069098344464) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 9150566947541339553850) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 114355585286180) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3449251) (lf 120952453464100) (lf 9731956875)) (node (lf 131403384971431) (lf 9297942725255005323292) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 123159932829786) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990869) (lf 107764957872184) (lf 1990869) (lf 1990869))) (node (node (lf 3691175955) (lf 1080971124630487086) (lf 107759387836464) (lf 3691175955)) (node (lf 1531963) (lf 864783492532666408) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 107764958093380) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 111063493083210) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 963883580894396494) (lf 945863681135755332) (lf 188431)) (node (lf 1630403) (lf 136351119769646) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1004418175020449804) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 1044909887320358920) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 81371108605972) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 1008911876090331200) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 122606687027238) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398537) (lf 734172510832263184) (lf 1044942872669356068) (lf 44533509398537)) (node (lf 11215908654132681310224) (lf 113260167282716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916741) (lf 963886874261880908) (lf 14295916741) (lf 14295916741)) (node (lf 16712130803) (lf 127550328922168) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 13087752250) (lf 846774590507515954) (lf 3959660571)) (node (lf 1548349) (lf 1008898681950797864) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 74773166489608) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 1044957723190165586) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 1008926176385433690) (lf 990906274479308880) (lf 1826959)) (node (lf 47834057990151) (lf 9150666020136072118318) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 81370236190740) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8560226073697495678984) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 882782497342357516) (lf 1335429)) (node (lf 1335331) (lf 92368640737296) (lf 1335331) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 136351656640566) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 945860935041040404) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3375457) (lf 7674728321559367811092) (lf 13624270987)) (node (lf 10994736874783047434250) (lf 8855391997673941401616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353681) (lf 9298239982621621616704) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279995991998988336) (lf 891806191083634730) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 8560199068592405823526) (lf 3422724115)) (node (lf 1466517) (lf 9298113862040845713436) (lf 1466517) (lf 1466517)) (node (lf 712789) (lf 8265105228598277226574) (lf 712789) (lf 712789)) (node (lf 8255135803) (lf 1004423676336767044) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 111057922768952) (lf 85837127537679366701088780)) (node (lf 1548445) (lf 8264961095818015064110) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 1044957718224109576) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 8559919828922833928200) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8560172032700990390284) (lf 1409392645)) (node (lf 56628540203047) (lf 9150368766067990708240) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 12818251812) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731940485) (lf 3342697) (lf 882796790993436708) (lf 9731940485)) (node (lf 12617859212) (lf 756690504405811228) (lf 12617859212) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 138552290541646) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056435) (lf 127556167467056) (lf 2056435) (lf 2056435))) (node (node (lf 10182981046450943836164) (lf 878304193193394216) (lf 127550328602672) (lf 10182981046450943836164)) (node (lf 1107989974220161174) (lf 9297942731852075089960) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139091) (lf 9150566962934502342742) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 1044943972181205062) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730829) (lf 16644333688) (lf 1044938474891575356) (lf 121508719730829)) (node (lf 96718788228421268288176160) (lf 7896071250339426730030) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1013431976714698912) (lf 76972189745164) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260681) (lf 1044909887320260616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 846758097832935444) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 8855274904083629555728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 12885524544) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 120959097602084) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3219847) (lf 103358120001572) (lf 11745222795)) (node (lf 1071961176664227982) (lf 7822239228152575868956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 131956428636256) (lf 6241820755) (lf 6241820755)) (node (lf 2040037) (lf 108858027065400) (lf 2040037) (lf 2040037))) (node (node (lf 14429642887) (lf 1135014320159031342) (lf 936859778536783920) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 9150449844055423057960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 860268901815189512) (lf 68725718605901) (lf 68725718605901)) (node (lf 974943) (lf 1004418179583852624) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 7674755370644922777670) (lf 1319063)) (node (lf 46734412128261) (lf 1080959575597350958) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1044912086343999500) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 936823494652919816) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454791) (lf 3227987) (lf 846758097833099284) (lf 92918464454791)) (node (lf 31338833158153) (lf 117657408552976) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 7896134310629814681664) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 1004410480183771174) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072136) (lf 819744752043212816) (lf 111057922768932) (lf 82209907429036952849072136)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1117009263874179148) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 882810542942093372) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 981891933633462330) (lf 882808885621522488) (lf 10537361547)) (node (lf 68723839311901) (lf 8855392010868080934952) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890978005) (lf 882780300131205128) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958079) (lf 1044956072647655516) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1080987068958376032) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 102266795671606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 1004400583371014164) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 666609713886167052) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 76973062094860) (lf 1335431)) (node (lf 417827) (lf 8855193839290336739344) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 981884780365316150) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642281) (lf 1004423673115541524) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 882786898073387028) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 9298122862643030704144) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 14362001484) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314385) (lf 107758515421232) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 1134996725959720976) (lf 909820588183715882) (lf 10403094675)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 8855419053356566134862) (lf 8120967253) (lf 8120967253)) (node (lf 16980598971) (lf 107764958199876) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 13825761358) (lf 990907372917112888) (lf 85837127663781805736230924)) (node (lf 532543) (lf 7084387489496965791790) (lf 532543) (lf 532543)) (node (lf 778319) (lf 666609717040283660) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 666607515399782408) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7748542315054057996300) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7600878292670588829712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 12482871354) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425576) (lf 107764957872164) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171471) (lf 3408241) (lf 91266713174052) (lf 1171471)) (node (lf 26941189349391) (lf 8264898035527627112476) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605092925651) (lf 131955623329876) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 927848736896958504) (lf 936852081955274800) (lf 14295474325)) (node (lf 4362543159) (lf 8264961092519480180776) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855819) (lf 9298167937122211463254) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598973) (lf 122608834936902) (lf 16980598973) (lf 16980598973))) (node (node (lf 8117414157133615939724) (lf 116553870311459) (lf 7748542345840383574084) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 9298023799943902789678) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 1004410478438940684) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 7674593206973476683784) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 801722100888240148) (lf 10134560903)) (node (lf 31338833174565) (lf 864770298393133072) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 119859653066816) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630988) (lf 127550328922148) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892968591) (lf 3506557) (lf 114354578456612) (lf 13892968591)) (node (lf 62125695688745) (lf 8855274910680699322396) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 138554572243056) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072789) (lf 114355585286200) (lf 2072789) (lf 2072789))) (node (node (lf 188425) (lf 13087719478) (lf 945870276460675120) (lf 188425)) (node (lf 138001394393259) (lf 116559507521576) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 74773166325768) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 1044949469739343952) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 1135020368882270286) (lf 936857581392625734) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9298086850338686091310) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 105013292859412) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 7674692286165279014920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3178841) (lf 945837291111645204) (lf 756683911430455428)) (node (lf 57728186064937) (lf 136349106503696) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192783) (lf 9298086860234290741312) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 1004417077253636134) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 864780748316999696) (lf 127550597431332) (lf 114908697059465)) (node (lf 11289920815357025861650) (lf 927827290380402716) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 1080981565829988428) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 891820484734795844) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 990895278289027128) (lf 14698111123)) (node (lf 12953559227) (lf 9298122875837170237480) (lf 12953559227) (lf 12953559227)) (node (lf 121510733455517) (lf 909832137216704520) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 122610311331932) (lf 8658067553) (lf 8658067553))) (node (node (lf 532513) (lf 1135039060579942512) (lf 532513) (lf 532513)) (node (lf 127007486173319) (lf 9150422830154240180278) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986815079) (lf 1004406080929234964) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p33246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143a199c3ab06650cde1d58336a42f035c90b4311844a0c42155c223055510261e78408880b0f3c2024401879e1002201c3cf0805109e1e8842688530f4421444d187a61342285c5a50a1514362d2850c877b0e9c1de43bb874e0eea2dcc5a10b7115262d185488a8b168c2a245438b46150a2a3c5a30a8d48361e8920c8b6f16842db45b58b4216d22ddc5a10b754bfe1e792fe89970f4c265439584160e52922c5a5248949361d5924ca61f012c913530d809a21e2467c11100ca09523eac8cf0fa90b5612882570c260b5203dc2d101b6034c03d47e58fca074a985c03f07bd20664678818a61301940f853078cee1a8a982c29b06c94c0e0398fc4a60305e40dc52ff80da186420452fd844a1c7c38c8310a5f7036c06b802c87bf0f141ef52f98b0616e297bd2f7068e0cfc59e52f798020d0c5a652f5875a034c91d52f383f20dc40b78198a5e3033c0f852ef83f6228c0cc87e190721f821b3c71f06cd0fa602383e8a5db183c31f52eb8ce619c42f348cd919e233259dc34d06960d1459d52e981720702973c11310752d5e1e886570bcd0da61d4836896832d5c1a3833f16812d5e5ab834318154b9609184d0a5c70064010807aa5c3018412b44cb8b46169426552df8c2e184c3bc52dd85360d9a17ec21f05f94b6e1728bbc899f0f4c09184cea5b31c7c1b4526d8f2249b296bc3d3099d4b5645a87b9912a1ee2969c2210c1e094a968c0c505910dae1d4836aa59f0ea438f836aa59b082405c810e85af0eb416b52cb874e082c1dd52c98bd61892963c2d3258b19fc33d85e687b70f141ed52c38a3a146c66c52bf82d205947fc43c18f420f02820d041257e40d421a904ea57f410495f843320714b062f583dea57f10e4820d0452082112c81852bd8a3a03be5e78c6505c229fa075c0ef1f8a03ac80a40ef81da03bc7c752bba0c205947e252b98ece1d7438652b78efa1cd23d8c3c90c9a1ec414c52b5887610dc8e952b380764ac214cc21d01160a62958c5ef07c1210e44a88428fa322543e847d390561f4a957c5d50bae1caa90ec619243911c62d0849301aa11c2956c7a104260efa45fc8db11ba22fa955c0d3021d0e561ca92a98f2a0efa953c78107694a962cc8789091616b2951c20f077d47ee05c80b323f6019401652a1878a11042f783dca53f0f3c2d385a508114a7610892888b7b1e842de480b81160a5a089c8d51015043608981d902194a6e0b29064a5330b7c1748a268b7b168410985bca52f0354085432d87460cb23dac7b510794a5601a83dc861b00b4910830d066d4a4e0498424a52305ec0bb842490072394401528f8b3216b40cb928d91321f6646e87d8a5171c6c38c85e6a513034c08852878c9e1a0a12ac22104a949f60498426a43b088490e504ba2ca10d48ab503da07a472c93e91bca07b40f421b8435209540f68f2844f20794a1632984270846009439085e69fd33f8c7f884351fd14a0e1d383c0a503072c07a45818e3a16043a3527f82e214ca93ec43d086a40ca93dc66b05be1a62918c5a701be48c293cc09308513e567f18ff1089e3e5293bd277239611348255277889611448195047a08e47bc22791c6a4e3166410392710b5a49d641a889f9142227a939c20f022149c610383b8a4df0124458802ca4db19c43bc526b8b4216142dc52698b460ea4394877887cf01341f341c384260f020e0c1c103aa070a116c5ed0459499e04c85db0bb21754155817d005949961309263845601d43f787b591ae1ed2930c10300fd497e33b86a6a4bb040c05e525b91761fc292cc7a71075495e13a822a845f086401c822ea4ab191c3315253843208ba928c3dd0cca493e41f88bb919222ea926c6ff02b20cda429c85311aa20ea925c85311aa1fb2924c01b0026491e081807ca48b1bfc0ac850e8f7b214c46a87bca4871c243858778a483012c1f3523f8cea1a9a91ec1d903ae0b5c3b78338a47719dc16b40858e3a1512041c0850022020a91bc5a10b791aae1e892368d4b1a943b086aaa473191c21c8664a46f195c04e8426a46b179c34186b70ef148ce2e186229163047c08e81f08ff3189445887f8a4631a04238522f875a0b52916c5a70d0211d28fdc1a1035202cc0f8811d044202f401681a1035247ea915c06b005948a62d38470909f2254427484791aa214a3d3c7a7108d22c646a88ae90f30f3491447fd91aa1ff2424c43922951eb63d68878902318041fa47a98f5222c2406c7ad102120063d488488ff71fec46b880c8f6310543d888009173214c46a88b8a45317e427d83eaa44f0f342fb83e685a30eb4168485b879a0f9a3d8c7b110b5203e46a87f88fff203c46487fea44b22743e4c8c30f91488e0a98157005948860aa815100590efe1d383bea43f031417080f6a43b01b412b521b903e239446c43b7873e0eda90cc07700f200b290bc7650ec20a7416a521589ae13848c352138d1e1a348d1521183ae077c0df520f9a16146c680520d82ee05ec214520ba416465c2279182a41710f421b918ca413088401085d904b108ae10c822aa40f0b8c1768a24a36f46dc3468689228146de8a1868f236d480e90191ff240b328c2458a70a4073294900ccd7090e29f28ffc48508f632c28fec06523f701a40f851f985c60bb451b51f780960faa855c4d909c242aa8fac3c509ca0f6a8f9c2070769) (ReplayFast.packedGroup 6 0x4e62954c20f25514f464428862a79f1d7c3b38746a79b0aac15b53cb8f261c7c3a353c9886e453a9e3c6f70ef14f1620693c38cde116a9e0c72306d21afe35f87788417082c9dfc79f077d4ef633782c6a77718949dcc7a90fdd4ede01d80aca76b018c03e53b38caa0aaa9d8c72706d51c7638e85790e8d4ebe062866b251d4eb60b7837103354eae1bb8781076d4ea698f80f4a74f07dc9d2d3a126ef0dd49bb53a3818a0b8407a53a18ace1dfc2d6539f85361d743b0836b03c24daa9ced36b0ed20daa9cdc16f27331c4c1ad53978f3a16ea9cac78127270edc9c8c737271f22f4417538d84820ce40f3923a8d3702fc0e5869aa717012c1f253598b4a4d629c4c7f710894e1e40187c48a671c5c2068532a70b0a7c32c538380f202dc0865381a4420ce29bfc4770b691f363e680f4a6fb1ca42a4537b816e02c401653798a92151c25e8594a6ef1c4c2b3877f113222f439a537589160bb4999537385c203149b75371809202f29b7c3b7267603d29b6c0d326d70a6c9175369918e1a5a9a2c65d0efa15bc0b88711081a1cdc9a28532a6cf220c3eb53658e6e1f863f088e08fbb066c3ee80f4a6c705cc299536185560aca9afc29305654d7606992cca6b7018412a52c7a58e16b2940d28103354d6637f8778a6af183c12a5355841a48da9a9c4770b794d460bd8546a69f19a422d534d8c32101a9a5c1e102154d260b8855b268f1c4429953459056237a9a1d25b0cc94d060c287290a8d1d2e09a81988d370d6c149922e8d2b1a6c3a58694a67f07e499ec78b076d4cee3e58834a673034c91745878b0e4c9299bc78d076d4cd6069931aa6671e341db9275a4ea16b2998c8c10d314cbe8a5844320394cb62209016a657066c94685ac918f20dc4635329842216e2993c211246d4c9610685b8a6474a9c03f53218b5a231644f88c4a63f21843e2531d81a60a6c98dc677245d4c66340922ea62f19bc16453158c1a18fa982c29325f3028415952dd8bee0f8a3eec7c90fb94b463d688408a631c4429852c78e6e4b0645e8898a56b489407b43c1874e0f02959c7b3112d4ac61059282a54f017402f81f0a533488419b529583a622aa947c0f50d2e1f363e688c6a50b19d4239527f8cea1a8293bc71111ad49c633b82d2904f209c45151fb809247ea186c3ab061949461e2925085ab088416a526d875a4b1a932c1fb251d49860199264a4af0e7c9385047a4ee411a91ec3a92609487e2d092f8a3eb10f495a51f3889e4aca5a0c03525812cee38d926c8f63022c3d848ed874a4b42475c3ad25b923a659d8b4091cf0bac94c48e5873e4a9a471c3c5256123761e292949017193440548db8f3e1a9a46bc59b24fd23560ed923c83871e740e14811878e2042116c219045923261e892849187010c93048a18bda495a113c219044d0ee61cf83b8858f0e941634297843a0a5a20cc3c908312256101921e8b5b16642d643f1878e0fc21fbc3c707ed0cbe1d1832e847f086c11f423b843608ea11ec21b047908e610d823885930e94164441587921052195c3a306550ca61d1832886af0e841ab42cb874a0b2a162c3a5058908a610c822885ff087c17f488b873e47ca1dac39f07690ece1cf83b287bb0f141ee4839807e47d21ecc3c507b10f861e283e0896f0f2c25b43f3878e0fca1fac3c707e90fe61e383f889670f2c25944bb879612ea25ac3cb096914be2cd852e8a67166c299445b8b3e116a3f3c8390fcd20de41c8836904f20e4413481d907220723e6c8390f99074e45081d28fbf22843ef48679142219a415c8a111151f2e45087ca801f20ac00747f790561fda3e1c82b0f851eee41587ba902b20ac40a47af912a1eba438c89510e11f0644a87c090f7225443d48c191862302432c8c310c922f646e88da910b2374442485f91ba217a410c8dd104122a647288a88f6723943d9488391ca220a430c8e510c1207e472881e902f239440b4893917a224a440c8bd110120a645e882891232324448486f919221ba42bc8c910ad202646488088f7f23243df486d91ae21b2403c8d7100d229646a88a48f4b23543d2487391aa21ca3adc8e90eb5232e476875a915b239c3ad48ab91d61d6a454c8e30eb51bb646586ec8b9322a42e448a7914e1722452c8a50b911fae45685c88fd322ac2e441d38fd2074a3f3c7eb03a51f8e3f381d28f671f8c0e9400f8f66003a3d7c7af001d1eae3d5800e8f4b1e940075313809a13dc1f5435987420d621adc3a106b514c62cd853088bb167c22e44138792104a20bc3c9082d10461e4841089730f2c25c50ab89ca42aa1b3c3a906cd0fa61e683e8810b168c04243c184260f02970c22125c147de1e691f696af088c5ab52d987524b62972c3d325c94a9610292a48533193414c529187a24a42949c3d1252549e61e89278a62317c4117526b841a49aa93ec3d124f90f9e1e683e6a4830f34920523b875a48ea169c3ad05a50b661d682d888eb169c23a45418b4615021f2c3cd07c90fae1e683ea87c70f341f1442b87a210aa212c3d10849108e1e8842288df169c237446d8b4e11b2239c5a708e50cd61d5833486730eac19c433b87560cea1b6c3a906d90d961d4836484af088412b42538442094a12cc22104b1134e1e984d2899b0f4c266425184420942203c3cf080d144e2d285128a231694288450f8b4a)) (q (ReplayFast.packedGroup 6 0x1a2c34393a8a9f70ea41d694f98cae02741554ea984561fbc75487a90d16188aa7bc22b0fda1fbca7ac7a70f520fdc28e8624a9b317e4a6c54f38fda08a2a71d3b90c455366a7183e710b6011ca6c8d56a9e3483c095c12b19f94eee2f68279277553be17682e5176553a6a748c24a9db297c51582e31509483e27f851d241d53ae2ea8426a9d30cfc1a28c72a9cf0964008885aa9cb09ec11654e382ca05a49868df8a9c3149469954df8f5a21329ddd3bb04595376019822ca9b71e342a69256953314742928a98953b2a7428d8aa4a9b3059c6b654d78b3e03340e95433a86632c423e8a7aa9ab0eac1d694d38c3201b412c54d18bee0f9aa5fc07d1cfb006c05e4e6d808217cc1f088451bcb1fdc92946619cfa37943308319297e39b2989c5f72625533e04487f50f8202b2a66c45f0d55532e02684f707c953269ec9252a98f18041f854c5809a0f92a61c53524f13a2e03184069d1317e41f14e798bf252c2733c063248d38b62fc8e788cc339b471686611d1209e43bb8765074e530c7338e8b0d462d52745c68b1d15530e3308288a97b13d41f14e838d721b8a330c6611cfb059c7364e7989ea47da739c3a9075639c609686c50621369e2fb94b08cc3379418c8e671c5a3a2c2f88e710cc201141d483ad1cda09c411487f111760ae41588091297a0aac32b8e791b4e1994331872f0d1a3a0c73e81b324b9369e21a8e728f7f1efc05546618cc2399a6b0cc95068a3022330ce2d1ac207b40ed83a704e619846d3810901d20a1c50a46618cc20ac2a60c495022119867388e2d1ac200cc13982270fe222ec1d483ad074e024474582ab0be252f42ea85cd050e1984a608b448cc32d6433086d30d0a18eaa60c3a706ea1cbc55981b31d0552fe73883b11ccd52f61d483ad0c8a191c155809d1cf11efe3df87f09ce74c3473954bb8c0201541fb54b98eca1dcc38654b78c024b22a5ac60d080d52ce359811b096d52c6023885aa95f1ae497254ad87560eb4a55c06104a14f5e24893d6a50b125494248a987421c4c45454a9902e20b2a53c78b04060bb49b754a580820f649c4822aa943175c20294a0a947088c11082d2a943132428946c38f2e18dc35146bf8d861afaa4fc7130e6d501601692fb2809527601e8226a937029c0fb819aa93317e49205497a45e0b5c14f82450bcd52563af8510a927084424b93d6a78703349e154918ebe1dbc351522b83e2049c915548f819e0344016548d8b0a522e3cc9324a9134cec1dc548782de52163898358a59f0e2496754838efe153c2d65481893a48daa3fc20f28e94e6e2b3819a90470dd49cd94671032208aa3ec56f26c951ee8b68ff304e643faa3cc27721a151de2f983dea5834b0439d54758f364a0a9b2c37526c951cea39827f04e243faa39d0d304f245b2a38d47128e643941399136a8e70a0413d90c0a8e33f147ed82751f5d1eae1c587aaa8df48840168303066d51b61838368a8d7488c288526f8122088c93754698b9a18e2a31c20f28c5519e1a2946582961bac197546387160eeaa30c51d0a4634a2a1bc16f06ea1c4ca1b545fa586331aa2ec3a10e2619a4454545b82b2144aa2cc51b0a4a332a8f5c38b0571470682091f52382113c8f5412b8a4a483a093c12b024e07c258fc5630aca153458f5457808e0202a2ac4bd0a15514e23a8498a8a304fc0dc544f8a42330258bc5630aca157458b544d841e4a0aa25c14b029a3072a24c01300360202a23c76125054aa61c792a8a88b08342c285b6a8870ea40bc81f0a88315ec2dd543f8eba1a9aa1ec68101be11caa1dc35b2873208441753f5a7ea0f7299bc207266d50de40f835aa6c71c5c9b1543599b2329ca19c479090e29ca692d4311a1a11e46925431890a329a9d7d3af154a2aa42428a86a75f4ebc243848b1a194ebe6a284891a15190e0fb877d014e4eba320c6410b96190a940c1f70f961f7c940542f814e07dc24393a1244b489407a47e381b6092c16b40e7897a143a072c16f074207dc073819501ca03a43f187d502d5039e3ed87d70faa1ecc073816aa85b014c11f542b898613f2a08c681282150a616881e70675509e3d085b8a84b07ec24293a0a847508c590856f1a15508e2b38563161150863b386f90dfe133c2a2541f808a01f2a0ec1510665506e0ac8510a8330cb440e88caa82f031c0628bdca58f1dfc9635415a5f60b5aa09c3d307a2150a34dc6670d35504606f82d6a81f05e40de48698fce21a2a06c17f03e1502e03880f6a8034a0c3af8761280150263ef8824a6cb05bc38993650335501e3f08734a56b0bac03992b4a80b0a7491754038742207c3d98359028a0bdc19b53fd84820b4c168876f27f9500612093ff85ae4ff60f38338a7f712f492253d586fe4f529fcc29b2633037c98c53f78f8621129fac62527e71ea441e476d8eda1d1a9f8c20d272d4f061d493c0a7df078408853ed808e0f929f5c615080d4fa60bd857b037d4cce1039332a7cf06141b4504ba09645229f2c2110f2648da9d4d3a908b53efe7f78fb504c63efa9f1c135032d4f861db93df83364f763ef8834a7b7031c07a53d9a7120f7a9d7c65d275d4f5e3ce9236a7ab4e7c14d83bf03aa07649ce480d8ed24daa3d5c79f2545161e3c98586829305240a382fd101a1eaa9e9c293273305bc9cc417782ea05dc016539986ea) (ReplayFast.packedGroup 6 0x38c0208315045637f43fa87f11086202426c83e11bda3cac6f594fb1c1a10d47134e4382ce0be208ac1151c850be674983171e7637e40208e731dc6137c17c4f3b83c6097474d4e93862e36ec7008f3b1d253d7612e8e9c9e77038c01e81e3062a3b3c77b825f04561fc440481631aea040c74e8f0907623c7c34682f49d2700f47398f0d0232078c1d483ab1d3a097411587f50fa23cec74980911dd217741888015017a062426d81369e770a4c79ac31505613cae15e83b105dd3bce12e825f1d353ba61d483ad1b0d3b560f18231050d3b269ec822c9d8713941ef4eb59d260af474e4e998a56105a72ec2291c0f496c3314dad8d12188a6c6c0ad0ab648e2547c68f0c451ede6d694fb1b891986300862281db1aa4087868f01da2a3a254c6b925ad0deea7a822a83c719841d583ad29b2078c96982850952397474c837b008200d46ae437b87560eb43078259003600449698285074e363471983191c760ec4703837b01c602f40d98eb518ad0dee1d583ad25a60a14307825900220c6471d8d5d0036014412d80750f6e1eec414884506f63b0c46e8ec78bde398a761c3ab075a183c12c801d002202e475a84f902853ad672b844b1cc50dee1d380bd14be06240d9813f06f6395c2b48a629c0f38cc1d88d5d03da076c1d381091c0e29726c6c3ab075a4b4c1428d8d1d6305a46b34d8d8be60eac1d692d304b608ac3f988290fea210c0b4831907560eb496982850c1e096400e80111ae60ec46b983df07ba13540a1818906f615a46c681b305713aa6600834518c93a6625483ab075a4b4c14281691ae93a462ee82aa9cbb12a41d583ad25a60a140b381691aad390e1d483ab1aa538860d980bc9c0f38cc0748da29bab010417c44a987560eb430782590036014400892d304b60a14a6a8e371d9e35b42f9804104561fd43dc80750952038c05e83ab075a4b4c1428d6d1c6e010412d94d50be608ac3fa87b910860f7c2548dd5036613847744dd587560eb496982851ada05946fc4d99850620f43d48345259112a676a8e9b1b6a015425441e3a9b2078c6cc85ed0bd638fa6cccf190be639720f1d4d903c619826bfc041299135e617682e5176935a62728dde895303a403a42f9a7b208aa0f1c3a90756078c17c8d69095200746a9c6bb062112a66b483ab075a094412c825b0bf612a471f8d791e3d12a61d483ab075a09642eb83110242094412d8e7329aa35fc2548e431e56354c7034d7f9cc63dc47138d53808208b426f93d889530ea41d583ad04b2175c1888121004617ec2ea825104b639cc2548e511bbe137c01f83df107a1ea4311868b1c6512a61e28219008208b43f687f50fde4ea43d388430f5253dc1ef83dd0c4635fc32d84271aa6229422a84a907e135a6a6a83ab075a3af47618e351d9201046b4825104b608b412d86010fde1ea4311868b1d3135a602080611ad209ec9d4822a9b270aac15842fba9f60ac217ccf191cba3b1c0208e73062e3dac71084df2991078e17b82f91e3239740f182fb1b25361e04882aa85f7535479a80551cba01047c083ab075a3adc139822b0fda1fd43d387b9108601d446e80e301d2112c21a8dd51eee3d2404994fb05f6096400880bd114f06dc15842fb8baa17ec93e845507e9078e0208f8107560eb4904822103d2078ca56806104b609642ea822b0fea210c1ee92a10896113c21a8f5d1eee37547a480430126040c93c802d017a14d40d9812e85f30be417d94fd114e35d478f94ad04b635e674e868b1acb538c11448a7a9aa01044538d991e7652b412d8ef3045a1fbc3d48705296d229e02094fd29ee35fca7d88a70c923594a568e910d16096ca719252914f53dc6bf88a70d5a1acc6bc4d7f808253f46bf94ad04b63aa26bcc04107560eb46a9825b04a2094ca568d79003617546c387a7085220ec29a83dd089636326a9c04107560eb47588d8704561fd442183dd07be112c22784d51b1a53fc6a94eb1808253f41d583ad00c209642ea822b0fea1fbc42187a90c461a2c75883dd0896113c75a94c31b5d229ea7b8041078a53f410f88a70fd620043fb8d7904b608b26bcd4d507560eb41288253295a014400d85d51af235fc2138455102153f6a6a83ab075a17ec300825900c235e2a7bc4350082494ca7ac7f510860f7217dc2f929aa0eac1d68e3f1aba390c73194ad00c2180412d8e3304b21a2c2eb8623115e22cc45d82fb1c923a8e21a925485f70f1410f94fb1c62192445282fb0cc50be610f94d507520eac1d68ea304b609ec12882531c7e390c7318051003617542eb85fb078a00d41558e310c920be4724842708aa20443d388011076229c46e82fb8d66540472842f98c920f1410f83a9075610d404583dd107622943d282fb05f22fe2751d4d529ea3bf47218f3b0082535411587f50fde210c3d483df29ee1a2c75154f78a4618a2a7ad4f71c7e398ca7a94fd1c9153d601a860100aa10d41ee883b29ea20f2a7ec0350c0201541e3821f29f638c432494fd116a1fa431286ad0d663944a8083dd10761e9c28e83f6aa030eac1d6844b089e395c6d184eb29ff14d404984d1085200742ea8258a9fb00d43008055109e210c1fb851707bd4ea601a87f510862374950844f086a4ea2a7bc60100aa00cca7b53a98c0201543f687f50fde1e9c3dc87a9102201d431181fd018e))) (q (q (ReplayFast.packedGroup 6 0x7ac7a98f7f1eea3c8c21b852b0bd600ec1f0883b10e608d418b8ecc847317b49de41eba97e3c7473085f303d6376401d82390d5d11662d185a7252507aea5f8f1d0d5e16842d185a703d63dec27c8e2502ca365c9498f4d08b210b4a2d8f60826f1f3c09b44598d5e07ac7bd8ef11e723cec2d385a325263d342c494bf1e3a13e4712803f09d63dbc26a8d510b4a165c25b8cfb1a062704672883b0a5a116279cc6af03d63dec27c8e2502ca365c2758f389de352fc78e86af0b423e1477886d11f02483c0954ef183d64ea47bd41eba97e3c7496c84b7108a1fdc7788e61008207aa778ce2502ce3bc20f5d4bf1e3a17cc35781eb0ec607743b88319062e1b641158ef1077e0cdc12d88e8896f52fc78e86af09aa12dc1ed52d9a97e3c7421992d8a97f1abc27d8e2502ca39e46cb54618b42169429294609d9f38b42d081dd03ca168c9868ece8d5f1abc78e94bf261a3892a5fc6af1e3a17e40b283e91b2d4d363a2858a8d5f3b8c7b784d9295912de0208e6088b31c443bf851b040221cc1e5811902ba12dc9a686af0fce228c4658459290552b62d085a528ef32e428d8cbca8b7040c24d542d8d461262095c5a10b4a04aa266c5a50b4613a426684cb003a175c94f54198b4216942d1851d29c14f862778ee2a7b316942d38e989e7316942d38f6f0a023a6479c44f189e23ad29ded389046d4ea62d085a30b214e4e2d185a7013a195c215458f8e8a163a7c0cf81086a3d329a6c0c901961e927b8c2ed1ee14d2e9c78732a6630cdc19c83050492179a96ccf811e994b5e06693bc9e7716942d185a11a66169c68b8cfd25263cea950c54d19dd48e62068cee918b23142d64f818b46169c9498dd9089e3e127bbc39b0e8d3dc63c586690406120c7b5cf5d0771231646286989ebb4cc44194f3b881a3d32795d38f0e693bce38185a10b4a1494a2f4eb58b4a168c75a4ee38d72132a767c1b90b193ad609184cc9b87370c97f8daa9d33018c2014e938e5206141b54e738b7e0f7a733c7810e224e4a731c2210511395e036934c9ca30e1496c4e4989de0fa271dc7970e192a760ea934a95332a6454e4e3180b608f2336c23d047e19b437594189c4f022421d8e988973171c25c4e0d8c1a1012700c4b700120fda6f9c4a50a961504295843b19e137ae32b84289bb74ee41154dd187360ae26e5c2bb1b730acc15c8381055502ae044843d015536c62c5817b0b2936762c5859502f615226abc27b29b93016044864718090fd6300805507e9352e301942c985718043124c05887a10525fdc65d197d2e5622783dc95af1bfca2d47fb8b9a172c22f84050036109a3e8c03900663e423dbc2a103020d9211dc23b1b611ebe96883e0873b0974115423b84760c646dc423b808217cc92987ed0ffa044c3fa8843047635fc1ce87b7108e203c0f18db5063e097c3e882fd0b8e171435686b3047e372c00387ae8fa3078c0068009023608fc6e585c30d721ebe9728529052a105a1cec3510532371427084d91ba2372c35c82f98a6a4b92161c04128ed08ee26a84f309f20f846e58dd10d66046c21982ff06a21eda11cc4d5299106463c685ac80b31f4c0c8805909aa35fa0c8c0590fa604540f18ebd1b7638040c8831f1d9d06460f18f5d007a08e477b8227022e13543f687f502261f4417e81370d66064478684eb1e2508e601e811703c608e411d405980b2355a11dc2c30fda08ac2e085bf05fa1fec11d42c3901e044c17c4239855a3ad202cce310fa6045411c8d9d09ca04546d880590f6e17cc02081e30586383411542c38fea210c1f08295886a376a02cc1171a9617cc02083c509ca36d40f1821b07520e741d583ad074e0c7c12f8bfb172a30141158353057a0b0c14a839707321fd43d78ad7185601640fc93ab0f6620b211ccd7f1be635fc6f584e50be601040f192531bf2389c6f687ed063e097c32482bd0ffa203c11c82969c6b07e49f04deb855a13946f54235823608d23f5c5f3046f010492942358d6612e2043c1e304360ea41d68237046a1fac3d28645010e0aaa718c115063535fe2f98d7e9be713946f948d3906e234a6b4c5c107bd30a60218e66976b1e1c1dc48138bde0f7a3e9c1151c7e38dc6d187d31ad238d40f1831f10261364728487b8b9a1774371481389aa204c35c812309a2398c0d985351c920c6421a8e3b07520eac1d38ad518060dc45fc481389c2395a3e9ce3503c60c7c1d483ab074e059c6ef87d3180a2fec1a58c2906321b4c71d837318551f4e71a81671bbe078c18f876503b60eac27984f91ca216e4359811b05fa204c43d84b70a36304a17cc23b0b8a0bf208ac3a9075639cc17c8e931c7e368c72883170d760c546ef83111c6e38ec08a84df002a00743e98e311dc638cc0f183a9075a0e9c15e83b1173e2ed456283750dbe2efa771c0b91c6e377c0b1807d1ab91f4e01f83a9074e53ec7748e491cc638cc322843507620f84422883f0fa622ec09b866506ea30ca5d1c3a9075a0e9c5d9837317453b1e407823c9d270be47638e3e85f30be42f983171aaf3b3c0b38e0085f30c5c74982f91aad383612e8dae9aaf355c70684e51ba9390e02194be9c2f005401180bc9c1b3bcc0f14dfd84c208aa6abcdf907520eac35d8311002a00740b4807d1aad08e6003823885f33a4c18b82f91c8639cc70b81e304be) (ReplayFast.packedGroup 6 0x126473f44ad8a0212b474046ad8b4216942d186ad198a331c2a68c9e8d5b053c2d085011d023b8c36c92c28cbf0104717458b80020f7a296c0470a5a17e427a83ea8a5b053c09885a503ba079474385f90a5a39246d581bb1d02063c2808af28a5b116473d85a50b4638b42fc8e871c923a04280852b1989133614d92ce8473136c11c84d51dc613947884239847e08e225bc84f0fe908e626a8ee309c6136c7b4414f847216942d3814e84731f3c266865f079614b42c580330c361ab421582390f8613ec25b8b41108a1fdca7247cf8b4a169c75392ff1cd11f0e30d87750ec61ab4296858b04f608e435185a50b4e1f0c97f8f3f0d1632fa3e1c61b0eea1d8c351828b1d1e1a2c5bb46ad8a5a05942c544cd8a5a162c30d84cb02ca10aa25bc5a50b4e12da11cc61b005e133421585a10b4a168c2d384d51d6a197c35692ff0f863c0426e82391e651f0e30d930d08551ab630d842b09aa3ad432f802f099a16842d186ad1cee137411c8e868d5b13549c5466d8bda1394373452da7b214b4794861b043514b69ec8e4727b23a9c34781ef0bda09d46b245158086024492e4239836616320f7c6010c06186c336802f099a1ab432f81ef09ae136411c8e2d0a5907be30186010a2a186c33681ef04f210ac01784cd009216fc37388790a591b9e0208ec88d5b186c33684cb085519b6301860102ce145232fc5a50b4e3a0497f8f2e8c9709e4115458b8b4a169c6be92ff1ac514562d285a71db24bfc73744cd8b4a169c6e141ef8b4a169c0f744cb89e63ad2215c42b1c5512c62f68275151d10ae0f58de30bda00bc6d084cb0b9a17e47028041085612c4708442b8b46169c049842a8997378c0178da103d6132c9208e048997168c2d384cb25263842265c5ed008212c621a83dd108a1fdc3e7822a895b13ac77144aba7e60f720dac05324c100be017939325f102b601c88a0805f00bc05680a1036a0ae220ac60300a609bc11e41b5836a16842d184f90b1d07be3018601029f38bc97f8e4681db10dc1ee40a9a7ee0f72017c0ad1c2200bc0548e1508ae385405081eb0eea07bc3b181dd0b4e03b46f840a9829e381401d81eb0bd610dc1ee883f117621143e180890b42168c2d384150b1a162c0c4872d1c5602a432384ad0cbd10560a78e05086e16942758e1b0a02327a0a7c21b029d08fe2d085a309ea4d34767421b8eea1d8c2d085a72859053e70a843108ae16842d285a719ca33a42808e1b0a2a13a4671402f9c2202b40f58e0b029e08fc7028e2b0b4e169497f8de927b2356c029826f005e133470d821b01120f2443485e90c8e10543f6822b1bc510563d284b1114908fe0568e11029e169c2d28e0b25fe37a410d83c903d621a42f5803b086e08fc1ee88431c56191c3f486ad0996386c25586e6847f07ac7088437007617ac26a83e1047e1cb4715883f117610dc2f586470cda197a11fce11086e00ec0f585eb09aa0f8441e87a9108a1f0c41d88471086382c056814f0b4e169497f8de9043602241e488691a9a16842cb85a3137e1fa420a8715047e1644312862303121e0c33480a90906192a373ce1103d6169c2d28e0b25fe37a44348437007617ac1f0883d0f5219b411f86228cdb1a2c6f8464b907a1ea441d880f0c4a1b9c455886708ba032c066823c847f098c6f1414f8112152c05081eb0b4207740f285a30b4e27040c481b906de2c4c70285eb007610dc0a784d50b120f846828ce71a0e20ec42288470f86105c05486470c96120410292c6829f382c0ee81e5014227040dc8b131c0a07ac3b18771029e356c031929f0b96175c3a2870d0dc5053e21b803b0bd6169c2d28e0b25fe37a410d8089079221a46a6859704de014c1ee883b107a3b8c40788470f4a1ea470d823f082e053c08d86250c46366432587830cd92c4e2d085a309ea4d324e0c5a10b46270470284f50b1927060f580890bd600ec21b83dd1076211c20b89bf8c8e38aa434c5a50b4e180c3008de925fe382a42cc86908b51dae2e385c31c0114b62d285a70c06180425bce7725fe3c02257c061010112b60718685093d0fbe2d285a30b4e34dc68d840d1a0108e62d285a70c06180474392ff1e6502b60f580ad04724c3442c852d1e2e10dc01d81eb0bd63b8c7b48089079216942d185a70ed633bc6788ce3137e0f8425684af081e20ec3d288a500a20fbc25b476b9dc613647b4452d90b21dac4e085eb16261384771852d1ee92c4e26e8df2938310ec77180a10ed616840ee81e50b463c442958df31a0a157c2b08d07160a0e6c0df48599dc63d0c7a38f0709ba11343b587630b42168c6788cf30a9e154467c8f77160108e677180a103ba07942d18e1f1c2206ec70d852b0472135c58942399c22387c7718e1b0a5610ec3b58df30b42168c2b08d04815b07ac11c8e1f015a38423e7c2751be102b6044843b09aa1f3c4398de30bda00e411787f50f82210c05683e1032638146ff84ef062a386c3578df68f9f1fb46f1822f8bda08ba357c52b046914b6228803b07c220ec422883f108e1f0c45d852c896f17ec94f8f32847313cc27d84d5096e08e47888f071e2e14ac3238e2710b21eb411a83171d8108e60f586af1cb60f1411c91f28d5f0f148f9883f117621143e1883b108e113c01d81eb0bd214b472694a504ea3ab2296c0890c8e105c0448d8c896f)) (q (ReplayFast.packedGroup 6 0x3ca624993269e4704a40f84f1da41640bc811843520493c5e7f98feb087a3e5a788c60707f1238e21a88e29bb7376c3304f07915e203c7184f0182b20ce2779cef31c613bd6020822a9de7203ca794ec79d8e1fb2778c01d00f90dee020837a9c63181c7184ee783ae48da771c1f906ee239272ec1091cba0432770c885105d07168ce81031fb9067e9258416833b06740e2819e9db311dc91b4ed3829605aa767c40501b60b42000c00107b935066a2851b1a813b3662b834b194d3b26631833f18293b06909919d0d16466a75ac06904ad3ace7598fdb04d23ef2759c28104ce4432756c27d04ca3eaa753c57703c93a86878900f086e43da747c05f0a2537a66f490f10886403a743ccc90a36335a740c51b199139fe03682549cf7337473bc52519ad387e06b8e1e9c5f1e1c0ff8e2e9cdf149466e4e698d16472a730ce691cc139ae34084989cd31a3c34690b09cc342a434590a69cbb084424c4e5b8ec21dbc3864e558dd6052c94a4e479caa1a347234e55a1fe1a3c87e4e4d887a116a724c46500da1012723c68b21f5378e0098de29c5f519ca5483b49c5720ec3d383f69c4f00c47d84e25824a07c270fc09105a1386e3fe821c9c2b079c0844e11a5aa01d2705c0550f691f063e080aa8f6b00d43da4e05830a1522700c0631c191ed603a87b511b937fe0bc83689bef034c1684691913a23043484df3859e1a0a6f8cdf121d610f48044df1889e10d48054de9888211248044de3803601f26ecc1d503c204226e7c2090371370e230927c9b7f018c2024dad85ca188a6d5c22123f536862f593f49b3317c472e4d97a94650126c8d2c5292d36363b4943e9b17080c9b7430d8bc60c326c1c5ef24a108ee08a823a8dcf17ac37340ed807603b26bec5e91b5935c60fd939a8c8712243214d6784064dca6b2c52307dd08e610282389ac700e41154d5b807a08aa6a8c5eb261535361d294d69a971494a274d39819a4f12299c1730a6534de10193a29a6b08149ba4b198be62c622d1c1550b4534ae1378d4a8fa301043e84d2786ea521a692c20d288134060fc93aa99df08349f44ce983f64e825a0c793243d0f161e291f290170f145a0421d843a202a0e1c3a70385222e3c6888a96ef13cca574b6d81aa4a1258cc04107b92c4e0ea81e1021d2a3e2f588dc938351c4138827f1f6d26fe5b6848116dd229629a84288c9717ac020864a91431bfca0d48798c12182c3bc432d8dd60cb2434c29b1d25213e2bd93f0908b0244046922e907b1e2432e92c128491fa60118015020a06bc05e47cf82f615123e1c20d0b6d1dc62ec85d10c711d8e03584028e2b077c0eb81ba8d5b00740a994a08cbf184420246218eee1dbc2d281570a22169e03381f08b47091c19c452d890e122c652452b84fa0a0ca3c44f199b6148466144cb841203440f8423d8c0608f211dc23b1b7512e60f1826104ba359a22cc5a701aa07c2215c70328bd103e2cc859d1a790fbe29085171a790f1e33c85e6847f1da4914423985ca031424592252549086e3c6925683cb084ca1341dd8d761b8a0b0c09b0a7a10a20a7c5a3281900be0fc93ac801700bc005861b0bf208fc9868160805f053c10d800b0b4216940ee81e50b46152c0178501261a06ec11c83c719fa156469943c78b4a168c2b2855119f508e62d085a50b462c0c58c854d163500be10d800b27c217e430d8dcf047200ba10dc61b001617e49f0814f261a086c2158239a96205946c5421b8bf238b498681610856012c1f584590a0252c410d81651b05086e2d085a50b4614ac6998cfb0ac6506469c86d107dd058621594b10a59002e30d800b0856132c0b042198a0252ca0b0c161029d07be2908517198d05863b8861b0ec61c3430d821b0eea1d8c2d085a50b4e186c35081610e0a332c66c8d250a023d5a0b0c7750ec6186c35085a51dce3bd477085010d123322095c6b909a5002e10c865f00c213c411c814f0bd600fc1ef883d0f5216942d1800b0d72134c00a8ef30102096ca5b405780c201f2005c4f10472053c2f5803f07be20f43d4800b0a3a140425c94b680171ab410c865f00c213c411c814f0b42169466381310bd600fc1ef883d0f52058441d87a703de0fc41fb80570f8613f400583c70b4a168c29294b70c42096c334847f0f1216b444b889910c222f422d8081198a010c2d085a503ba07942d1840f081a229438a812b0da2340c2c892b706de06e23e1c5eb03de16842d285a328c2349c694862108fe1e2433485ad112e218491c845a8ed70bac07b46ad89e208e40a785eb007e0f7c41e87a91082220409885a50b46152c27e9461296e1ab429392a11a4d1ab60a785010971197e0b381651ae114b60b28d9089e313c40b38ed289e3053c3ba87630b4a168c30d802f085636fc2658f231e22140427884f91e2e1164783852b1d421a8c3458d3489e33c8c3ba87630b42169430d8ea10d461a2c69d85211a5512e672a82751d6512b629584b91c4d08660a7861b043239dc256852d02ca358a256c5a50b46169c017842b1b5613c422c8e811cf614046568cc5081a327a10cc14f03de186c2f5865f095a10ac71782190d5a132c74046ad878e140426c83df10761e9c439876b114a1acc18b8e6a895b197c2f5823907be20f43d486ad1d0e053c0f785a10b4a169c77986210d0a12b46568cc708fe) (q (ReplayFast.packedGroup 6 0xe5c09c81b886bb3514a49835c8d5b1da43b790a6897f0334165435d897e351435686750ce219cc1ae92f1275718cc352435d8cea19c4339835d25e34eaca2c435d820652bc08380790ede1744712952306ba549c9784e25857202c408080fb1c49548e08182b2a78b0e049ba4c4f87320ae2356c761289a12fc6a286ad189e01dca9152b38ef6324a627c63308551ab625f86ad1a8925ae4ca833f12d51ab64dc93c5295e01dc33a865f00f21dbc60b8c65179e2bec66c8cb50746052c0ff85990f1a03342908cc10d5a1a9423b8ca728b21594a3594550b5a0acc1508c4f25651ab6a5780790d3a18cc3569458a78b19d4339876f02061a9431989b9136e33649e292ea8f6f0e0418087b6aa5f0a4c157552d8eee1dd40928f229a8b1d84a268d44aa570e5c15c5529aa56468a978c7770eea540ca9492f0aa5740b4227918aaa3b15dc9944f2f84220354249810e9a8b3514108951d05660ae432883812a06033c08784931e5d50dea1b882ca5331e2c1da435d85420d7494c55298132540aa93c15928b150fea01882c9a8b3514a16c52528493cbea1686830c260a226a2ce7b1a8a50fc79755258a4a26aaa8ec4bf0206177c058807729ee54740ef95210ede0cdca91d4190511548611281292431547625f80790162040c2ef94f70eee03ec3ba81012a3a07c2a8fc5db0bc21a0aa8ece6305124884a274e25856238941119218aa371e1c1da45df879e177a712c7770ed21dd41588e252a0554660918142aa2f052c1944adb86e62b6aa3cd47918ad35066a085250a3a34ea204c611081146ce8da868b2365545621b909eaa27197496345df87a2177ca88c0d508dd543e1a887b0aa1b2b8c32e8aea81a30344037550b8ed20ab41b49502a4c701546b0c03324c530c66188d609c1710d4705544f80d2506225fc761289e4c9c9b7810d097e1dbca2694592472144428794251a96130414892c1285a174c1fe937aa9ff318c1a58cdca8db1da4158946d2a05513e25f944f092650b4148544fa89e02c405b84bf09321194a2c876f28d6174ca7f55098b4651baa27c4bf0ede3854a27849308ca541e2889458a89f516ca2755058a46147465c55038ca20aaaa80c6dd29ff4b0414854fd91425162a7bc5f5258153d60099360a9e7082405c8108a9cb4ca424c54e18c22100270ac1d71c295376068815500dd536600f801b0022091c910806e9fd7325c5738375187112fea498feb26de12fca2c54d786963362a5fc34b196912fe35286330cea19c4339876f2472492c288865f003e179c25f8d4b085633627f5c67529261a743398feb0ede52fc05b80b105160884a2fd46b28b35164a2f54d58b460c32a35d23928d54dbe0eb936ea99307d457254bf821a1a7414854af84460acaa27c683285a513aa12cc61284a335aa54c7870f163372a50caf9292f0b8c5635487997e0b8c5e25479994a0b8c5e0546199920b8c5e3545b8ca20acaa27c613051551065e782e319b950fe1718bcea85b1ddc3b487750ec221e496085cd0d05313e0b8816f189d50a62b7855b1a091ed62f787b48bbf17642ef54198eee1da43ba87612831509e32784269a8b351464882e317d550961718bca9437023c04681f0937f26fc50d84791431506e0338404a8334b7c12c53ef83aa4fbaa06c3011ca250160ef8336a803193c93e53f79a963362356c6730cea04346df876f25d61ab4288948f03ae043a9fac023028510ae292842aa7e707841b6495ba586256a1bec37d25594d6e0eb935aa437486ca4f49038ce619d43b785230a3a24144818a75273629da9f4d39b178d10ae33986750ede148c215924b135a32f44d593e7897e4baa9f0c17103a52f8e28e8be2a7b3148c62d438f871e4ab29e8c59f11514f166df8d4b0a3643dc6654e6b8cee39aa6ffc38306130c246ff495d868a25729dec34511f14eb61118221044a50a29d5c76f0b4649340ac865f0d8a144a724c6111c914ea61108286a747175c2ee8682a7430e3495648858b3e14cc38b8884a7374944975539383ae143a9bac30927cd4dce19b833502aa09529b7c1e702214d6e0f3810ea69b12fc287530b83aa0efa3f0c56d0fc14bfe12c8286a5df077c04245df8bbe1a0a96cc17907064b3e1808368a58708841128334910b221445652c18c1218e21e3c67d078d4a861848368a15b42b426c909e8427084ca3a529f87060da2942c1791ca149d61209256a4c301240a15257860a0cd2928c4bf2497143c2858157080948e61e983cf0a151b1611283d30d8a179a90fd40104822352907c38f0779482e1828336a3f7010c04051f3844608846fb50f7897e142a4e0c9c104fa51c2070c0e103e13d1e2888f470a1542c629990a9a7a234e2853c54903be144a807c71102e21f8639a81998fc206627f9c71306ad3fbe2928bce9fd739246df828a9f633ec487d825d2231233e9ad88ce9f6309d413490ba9f0b14945de4f81826a0672541c52515053dfe37588a89ef719d424d4f77860249327bac1590675082e1c6820a937f16a424389be9edf05bc0e94f69a5de16b27b0c24105113d5e0ea85449ea733742918cbe9c4b05f4712836898630d2c19f8c309e9b082422c4f4782a613427a1cf43050209d47da4f43a1f609cc7f7488b8f1a49d44454f3f98ca3cee2928c609e73055c12c4f3380820f82797c52518c9) (ReplayFast.packedGroup 6 0x140c81346058ce21a7414882b31bc60aaa281c0a72a9d0c9e1b782b8828f0d742158993140a19c4184876f1236051caa185a32a6a53d403e82910c661a7497f92ea828f0d742158675141e28dc0668a0d14da0ddc3c0839f1236167c4c981f5076a20d40a3847727564bac0fa87690ede2a8452381d2828f0d745068a6d06ee07d43c083b5106a219c2158675141e28dc066839f0b3e199c22e882d103e20d41ae81f50612199c15c838114b205bc4548d2703a61ac43028503064e051c376881505f9283e5488bdd05c231f2506cbf3155928163b0954b140a2a94506842b0cea557c50792b30612280c333876f03fa28cc61b8ae518f60e841ba816f0e26167c72a92db28061f5caad949b18dd28ce0fe955f073e0d2c1708ac917522f6c1bb816f0e26167c4728835105a074c0a59403172d283664982e117d9281e60682e117392816507842b0cea0d74333876f140e2a945348a33154e283452a8a8d03fe0d2c5028a4302de1c4c2cf80cd287e2392552c525141d295ea7c82b2941f10ac33a835d154a551c5668bf3140e283c6758ce8941f283c17093771759283e9bb8c3a940f0c24501c381057110ae2158995861254aa215c7612a960c246278a03132a0d7455483092a6a10ac5f08a071fd655245078c388e9715b43a54a0f86ba2aa40fe877b1776481c41287df141e15bc6384a0f82de526c6384a07aa6a07f41a582e115962eac1bb88e5105a207c6bc442b85da10acaa482ed05ca54d45cf83091af2209450787df02de0dd45034a0f8ade2eca503d49b1765280e1848c4f06ba2654555835d17e22aa4a9d95351546280c5358a0f146a295c1a588e52872481a501c35d2a6a2a8c5f88aa92a762f5c5038a030696289c903881f11b2555ca4f865d17c9281e9cd8a06a40f05bc38983a10cce1dbc693939905ee0afc9268337146205142ce86e92529280e1ae83092a6a2fc4159835d15462aa4a9d8293140535e69af939897df207c9e94bd7a40e292a551ca05140e0dd452549958ec2552c4ca4a458cba527a4cad52706ba2aa44ca8a4506de0e041cc8aa317c22f5caa48c39177605bc40b87d72a6e31c25ebc2e1159655040538bd6954707f4176878305ca55242158aa317dd205e40b881f28ce0af49cc4a0397ca19745018a071496555c640d21b2731280e17188e5240e50dc5014aa3814e2eca522ca4515464ab48fc4aa386ba29149568bb6948b0d743b0954b154526564ca8a4486130c241ae8c811af150662bd9350990302cc05d941900423202521d2b314d22a345538a4314aa07fc2cf86eb06e622a4416951aa5671e1c959555f818e03145ed52db980e0b845cb4aa5a5b62a92aaec0430179556e637856f192555662b78c56aaaf297c2b78a06aaab299c0b88a06940b0dcc1bb8a049af30d741848e7d19034f9c1484be597ca28aa54bcd79152e32025f8c1ff03ea281a5f0c42b05c22fc254bc2e117c1298e5318a9705c628baaa9c38106d5513e18d86cf02852aae5558a6ea833398c3b7950905220a240309418973322f43984995932a0bb45cc499393262472984c7770eea513c9848258aaa315242c64ceb890e1204675554f98e60b845ec4acd95d20b845664bf397e60b8464c554786ba29faa9ec6cd0dba4baa9cdc2e3140526564ca8c08a57b19d43b792bd0a4654f49cd53c585c24f14aa3554da86629c2184c7610612552e1c583bcaa6754cc158554995ce0b945624bef85ca2fbc5d9947d173d55060fe82ed05c20d2c5f88acb17ae2eac1bb856f005e4f74a8d55358ed21dbc1c09405860250141b4442b992e0b945df430988561dbca9a86330d3a550418492c325fe54f49754309aa6a19c4319860906ba0c229e2d2bd0a464f12aa3c2e1179d5506a9a95410c660d7448152ff8ec21dbc904cee724150c263b4920906124bfa904c02124124f9c14352ff9cfa390c97f55418cea19c4319860901420d743b4876f14da247451b8a9112360e7c0ff92eb0612167c06686cd14222ab41bb8aa1148e1f943ec819b0ade2a1a523c1450296482c5234aa182e205bc55055378ade526a5f7c2e517dd3c4602d8f10a7cf010c03e4a45947654dc522442b86ba2a8caa086750c6618243b793f728b210ac91c924b12a24f9aaa0c35d2a822a8aaa1d5432a8b0d2c1a28a3aaa8729b419f8a46aa8318cc1ae842b14fd26561728b8e93272654170895292a3264c1708950aa7f39f4202553d92960b844c4553b8f0e1e0c53555398eee1dd43b0876f07320ac411186cd078e194491a4b9985c22e62a9bc2e3144501be1fe806e86130e5c18482b0a7d32f5c1708c70955728e41718aaa8613088c6c383090bcd4e6e4c28c5b273631729e2c6750ede252c4a493e917892a8652c93c5154154d68fc952786ba2eda5f7cbb30cba2efa5dbca5d17de29f2518cbb72a4e28c25f2c2e314bd2ede5db82e505c232225dbcbb705da2f92a93ca6505c62a6a96dcbeb05c23242551caa9154647e6a9a9526954747e42928aa2a3f329745f7c2e314512aa655491f9192a0b845f751f9a3f24b6a554caa923f229b29fbcd4b27ee148c65e553585da0b945d84be78a362f9a5f1c52517c554ce04880bc804b005c01280bcaa632f2c1708a7a9cfb004473e5527979a0b84631435d86ba4bc605c952aa14f1dbc285923927cd35161cb82ae8373))))) (q (q (q (ReplayFast.packedGroup 6 0x4752512c61304a9264687e843521e5246e1318fbc8fcb012427695188eeb3f3c13c8fac8ddb059483540d19236034430486218dba1b4c31f40d181a2177e35284971519034606887690ec20e6405c87470dbe177c24c858d0d0219e423082b10446361c5168a248bbf1dbc06881050c421da43b083990dbe1d1c2bc86cd1e8e1b4c4cb40d1a7de264405880b9284e03448f9929d0fc9034637689912a3e177c05886dd07324dbc9f787770ed21dd43b0953928da4b7c068937a93231a0433e85df144d1bb63bb86111512084454646218ed21d841e7861108ca197c36f801f07321bb43a393a30c41253e8a9845722b5251e53789b105d226124a2cc8f05be2ee249ccb8505c62cc249ac9351272264416f894692730ba416d894e926b251449a82e312712a3636f8a8c95231dbc5274a8d8da64fda544d36f27de044422c941a94df2cb45a682e316cd299e5ad8b6708f62d72532c52118b528361b88a0c9327264c6514a5b933626ac24289b094b31e244624a5596d22d9428c8b6094a70d1c62b4a518cf249e4a884a4394863efa527d45f149754944db4a4988f232ca523cb690a4a2d9251fc5830b7526565b48b5f0a3e2d92310c4010cbe265451f85390c41290e521826f04f642ea521d0fb04c24462520c467250d28fe32f8995003a134251dc03d1f45246e3b48761123619c433a867729260e6462780b101720ac43a3927d04460aac36f953d0b1a28b61e98e0492371b4c36f8a2d23e6246c3764a39993a28de2918ca694671a246524a2f885e11048a34a2d945a0e646278e250206177a516c6d32a0128160ff8a04944b1b745124a278dba54e2512c6cd078d288e6318c57090a3182508c33f15a5283e3c58f5d267d28360b78e34940f40bc2189196900f0d2c4034a05840253224ccd43119b9265ea828cc10a2e332a4cac76f0c22492ca704993a3fe335a4b5caf7005e31022c0c34b0b0125464a8896a92bb0cfc5fe488592ce275449789c512f627bc37585591109256e3c583b892af1474643437b8be60dea4aac47f193525461a5895c92371dbc4dc92392a09241e3c58696920726e429289ac9203352c65148f383ea4f8a413c8c7267920863a7835a902f4b0c998410b83ae079c08541998e2605bc0cc47378ed205f4a96836c8333066439b4807867e2b62402c29b07020ac23f2c3990ed21d843a386ed0dbe0f4caa846ed8dba1b34962467399d2209c9cc460581ce16422c0c33f185d140e19f8bfe88bb0e6c2c04327840a0c9a215d041238247d4228844d23890d762bd93248613242c23c8906828f26541848c4f028d0c9e05385652655051e3b0954b028e0c9c566835d061210ac22e8673257a0c241ae842b08ba19cc9e28327828e0d74184842b08ba240c50842bfa04e03a47eb4147861210ac5028147057e0d74193850306ba0c24215845d0ce60d7495e450383ea0d2c170852306ee23944168605295e140a302c02705720acc1c095028a07207c22e82b9070235e433986710bce19d43b78ba524a214745d3432788ba19cc33887610ede0c9c4cb89990bce0ae41b783810c0a30f428186ed068a482450346ed8cea31fc2cf89990ce619c44cb85e70ede039409a8c8524a21474646432783ea19d433986710ede0e7c1a582e112aa255c5ef85e70b3e031c193951b106a0ae41c08baf02de074c281c1450296482c503445da7560ae41c08604857f051c0fa842b0cea19cc338830906ba199c3b782bf08ee4eac22e877b0a0623fc5138a6112020e94066859f0bce0ae41c08a4b02de1c4c72a88051475140e1ae842b028e0afc23b93ab08ba140c0fa8a050ce619c418487610ede0d2c472882d100e167c41083810dda52bc3f285e7241207d41a588e5105a148c1ae8667123623cc0fa834b11ca20b429188170d9e294248dc77b144a3dfc511482186120ae2403c1f506962394416881f0cea28b415c8381149e205c6938a3f05ee493428e8a888a071dec0fa86750ce619c43b4866706de2a8c1bb953511fe289c53089011476179c1d280cd0b3e4dd4aaa8a670e22395222ec35d15010afe0a381f5085619cc338830906ba199c3b785030ef60c9c15f859f05720e0430293ab0dda1174aa2834b068a256c51389011496179c1d2816f0e262016905814502b2074c53286e911551176215825b06124eac342845d05ea201c3f7902721be00e4113445d86ba10ac12d830903ea0ae41c086ed0b3e19cc33886850cce1dbc1cf88e5106a20b4433881f08ba116c1f687e5295e179c4028821060a482c926851d028a3dbc52948218a46208440b88f38d9e2902410ca510a3a429c529480585e628944028e1b27311f960fa88f511fa05bc3898817280623e2376c0cd11ea23cc29192eb0d9e28ba15fc1f50cea1dbc5308a2d06962394416881f05720e043028a4f02de1c4c40b9399147e0afc76f94028a0707d433a876f123e29bc4908a3915260e7c1a580cd0b3e0c9ca8d882d05720e0452d860502de4eac3d992eb028a052c9058a48828f28141ae8a0d028e140c215835d0cea505c4a8899306121d843b782b9070218149d592eb0dda30ec904816f177a0e941ae8675141e167c0fa83091816052c3f282b310424f4a376c7610ede0b8419f92091735140e215835d0cea283c0a3850308fa553a281c42b06ba0c2415c83810c0a) (ReplayFast.packedGroup 6 0x106c0f3924f0bcd08fe0ef81e7047e1522aa0c599135554ee20d89ab0bcd54e60f084690a9154de286850b03ce1dbc23953939cfe1bcc9c95391a7220ed2a96d3dd0769549e2cd859d19891ef63c987bcaa4b54142cf859b039a1d346578c5f19aa328457a8a790cea0ddc05392291c6a37ac17093191791547e2cd8cbb0a46334aa82ccd12a0a3282a80c59f0b3654046578ca101aa54162448a78aa03166c66854f58b36166466754e183ce144aa6fc1e10a914df60c2937c8d5b1ab423654c98e421c942f354c78cea48a2a53c0d508e5527e02683eaa8f7537c1f9546d8b3a1664663543f813610a2a1bc0170052050a9fac01327e950ce30586f70bcd000e2cf859b0005346e2cf859d0b32346c68b94318f3216d2326c59f0b36022c3268418a8371e4c2da448d8b3e16642179389091a21b442a532b803a050a438c59f0b324caa435c57b0f8510462cf859b0b321a3c246886b10e2211c45a84110b8612c2a0bc43f1ef9104e2cf859908821a24246400390961e9c42b883b0826000c1ee53698b3e166c9b4540989da4b9217cc4ed05f1500e12d837aa7c74b441ef4459820211629e9c25b04514f16049802ca7470244016539b811a024c91453898b3e166c3238410a6ef167c2ce94c6a6eb09e46ad53698112104a9afc18f0ae54d362cd859d023212d2447c413108e223a99ec12300594cc63ce85b4a657329464d903d19454c8602a83f2a40f167c2cc9206a62f1acc17e44dd89ba39b2988c647082d0e762f9839ca5ff1e242d6488b840e222a96dd54d2866328c2408c9aa57b0eac37a87788dcb1b943b7832f04620b5a6f5c09d1bd548ee24a80d3247649d60369274a56718c431585e6a50f1e7433a85bb03b211ca8fed1fd04b149d630c8404a49f1bec288522b8baa173431f521b8e2210340b888d726ce526a905c16f27325024a4d46c18d56482c21346bd8d821af43bc520f8dee1de43608512a417035c9175209815a09d43f8880905e1481e58c883f091947e6307825690df29c40398b5a907f21bc41f51f58d6e1ad43bc51c5827204f497d51c18f2e497a89fcd3f06e6313288cc0cd262d443637886ef0bcd441e33588eca1ff1e6c95846978cd2120c34b50a78406429a879c2110f424a0a3dec5830b6902ae05587bd180942fe101807305ce429ea4480f6a08b0bb44ad5041892240f633a879d0d51324e06a92cc966701ac2034a978de61442509ca131666287c1708b5494c72a5c5314c8f991e324c13c826d2165409630a87789fd321e431c4fdb9f5619025dbd1f9176d284e7ed82ed05c6284a7edcb2b05ca28527e7ce5705ae1a04a704fc38f3216e27e0d4a3005a4bec03082d69f7f0974138910c9f77088416c412b825613f27dbc203076d3ec6a4480f49f570a1c30786389f17175c31c4f7f8bae506a6a9cd53063501fe03f805d00c611ca7b7c483294d323e89b8c8f2181373e031807e837307640f080b91b9e06e409e948e8847194c2114f5d8ed21d743514f019b0e0ac2761d1b7227d3a3e318862b251507ae31686332515002e00581ea9cff1e6491b4ac18f164da41d948c58f1207ec4624aaf955e2b041718ab29c4b0dcc5584e1b968e2ad41b88b4c9c0b2acc5ac837516892c961b98b24928b1e243bf8c969273251449c4dff99b631841bb8af6806300c476140ed8bd603b2321c2e50c852b963288ae4945b17cc51647e583661f9251fc793147d2fc60fe8bf09be71bdc9a64dc38f2a483a6c1c6f924e935e639493749a9717c46b14d098e4637fa675c6ff1e01332e30c8e7e97fb193c6e14a8d879e48aa42cc59f10b105260a5814881a30e640688bed0ec24c9c5464bf380c63a3a1f7cbf317fa0fba649d10704be4342232c4650cbd323e1319100991b11242179024990b44e4895844f202930be6178d0c98fb44e48959015218217bc63e938926212fa681e8be908821124217903095472a8c1a6834718e531fe63f8c85088211248114c85a04e113c8c24c7fa33a4634221902e98fb0f7458c803b200d0f6692783d8987b10bc8c14c37842216ea617c5251a11302e08186a497ff005400e808097fb148c5f9ccbd1982146465c4bed82060ae25f4cbe90862110c8e24be9a07210b48224be596ce2d942428b5a97c3161c9fb4bb99f622ee25efc017003e02025eec0630cbd29be5378bdd179a0b6c6314bdd85be0ba45d8489180c228922b8c1df0a890f861f08571112220fa5edcb29155e0dc45954bd7888e11348a44bb9a196458c1319104975f1a7408640d181a2313a5d6c0d302112eae309825297530d0c6034ba7868630224a2c94505b60ba45f4495792ae32425d2c78926421a5a5cdcb4d06962da249cc93916a5241e483895a972f0c041b346918f121a442d64ae58c2637ca56ccfc5226e09bc8804ad3969a086c5b24acd9f2e09b47c54ac9959a439c5648fb8959b2b34564825f1f852b367ee8261221d2b2613b826b217d2ab6554947a9557113c6c14aa99fa209ec8694aa7920e4cf24aac9551949241e4638906954b146c68c4aa396e20d2c5a74aa184ee3eea549c7eb27122c6248dca9312363edc7d5826d1f5d246e48d827904be3f0248dc91b1fb52a4e549828304d609dc85e4a93952642d413790e4952709ec130910c95133fa421684411fd928b62f785eb21fd289e2f685f10be6)) (q (ReplayFast.packedGroup 6 0x110458e8c891e1e0ddc26d87e08683104410b87930f3a1e6411f875f08ee55243718e890682330466e8ca713ce33821a0c23f042e1e4c3cc847708221d7caa486e30f3a3a243d08753039a07243a6834108ce1f0c4368a3088cf17d43a981cd03921d342a5857b1462555c2338cc318b621c45784a3195da315c6548ed9193921c61bb85b2868308fc10b87930f3211dc208875f2a921b8c3d0879d0bea3a24766955710da14d4922846718220d0462d4411842e53d420888710b361e841a58c5e8c43083c1dd44118b3616646679527042e1e742cd8cd1042e1e84438823f0b36317c31085f90bea23847908e6508223e0c30f86e691c31d5c0e4874d0d121a347a54621847e085c3c988710e061b8c26a859b08ee33543ce8ca12a02541432e8621042218e42db8f8309ea187c79086e71cc921c6a7a82170b361e6466947cf842216da2d9c735271e546a11fc2170b661e6411f86cf2a3d16ce2cc937f047f1ae410b875d0ebe16742cc823f0a8a1f3c0ef86cf0b6621c42878d29163615ac7b384db09b238749868f1490e316cc10b875d0d7208fc2a281df0ebe16742cc850f19f916ce10b84770eba1ae411f83cb8a8a07542db423f8d9e085c3a0875d0ea607243a6859d0b3208fc2d98595079634fc69487970f3e34f46438d09227e4b9447088370696546a3ded38f076d1726236953924510f2e2ce85991a7634fc69486b919fa36c432e83cb0a9116ce11f82170e82152c35c8761039a1d342ce84770f3a1e842bd85b3287a11b423980d5146217243de8c8919fe2c7454d8377014e38d23dec75303921d342ce87bd160631ac1bb83b7271e4ada3dec59d091219741e58a948b932a7c6a184891a0516ce10b85b3047e1ae42eb87650ec21d742cb84772a7248a429e8b3303e10f2e2098f73261a136c714423f842e1d042a586b90b9e175c3b0875d0ebe1d4c0e48477047e54e49148e8907961e643ce87a10af618e42338c9d197e2bc46618c5b091a0ddc7c1868f2729119e7448413146e12347a943cb9d121d042cc93f70f2e32f466b8cdb10e2328a11fd4e108e5085e23b87bd1a4a085c35c86b5079653d411f850e8797085c35c8d250b2e11dc1e584672a6d085e2e487bd042e1664356c6e11979172623b8d250b921ab43de85970b3226ac6a746ad87a60f441e786ac9a9f0f1caa395432992179c20d922903da353c3bc537f8b36333a903c4bd197934cea6485e70836151a692d46d0f7b3494071937f0a96166c23b92370b7a4d540ec8d330aee1ef4a924d3388ee349410b954f193934969bf859b08ee34942bb932714f1349610b8477264e29d2626c48d082530b635b86b90f9d279eaab88718cba104a10bc523042d11ae0c2872906d1103e7b984df1e41085e10b846b081e16742cc88711636279c4f4859b1a661d4c2cb81cd03921d3436b86d30d9243fc69f83c7190e34949039269189a4b9446c88e1103e20dc1ac88e505ee0d1c19f8b7d185a4af419a824929914b9639a856919f9481e37a8c2d19fa0cfc2b48f2b076934962ce859913ce27a42cd8d3306de349489f48718b3a16644f389e90b3634cc3a981cd03921d3436b86d30d9234fc1e3887106de0dd46268d259d260a8c886926888d7085c23584771a4a1d4c0e681c90e9a16742de85b50af231745798ccd1db30ddc43846a18c1a3a2a235d527042f11ac2cd8599199e085c0ec8ed888d7085c0ec8477246e11aa29fc4431bb911ae10b81ed0b2e11ac8fa859908ee14fc6a7846d07a226ac35095429e970ee4469c8d30e0d3aee6518a7b0912335a6a7c7670a0a54e229fc1ed03ce165c23b87790a7e0f3c1fd84690b3226aca6489c3aaae328a29fc5130a7e11b2235c21703ce1dbc235851090db21b478a84411ef921c62b694070e9521b621f84451e4121562fa86e28c4319f41fd8472842f085c2e4c59b08ee53d4993923f2a09104626a8f2109ca136471492e51ee5085e26a8477082248a435083e3042e104a1e5d1f50d72172210bc41108ee48a435083cb0882085a1e5c47708e60fec914841b07a2165c2cc83cb1336179caa885c98d6a07a428743cb87a21ae429a85e70b6a270a10bd22908e613541f183fb07a2165c6a791f52aa22d5c1108217044a3a5473a8e411d7e19242f883cb1e1e141429f87788797165c6a791f509aa166c2ce83cb09ae1acc08d8f15097614ec43e87ad0ef21fdc2e486f30c061b8c78d93d30c411a8626a859908ee17e42fa86a10826215478d868919ae16d429a93931ea521562fc84130bea166423b844110e2328c34485b50a6a13647b644139e4213642708f730a6a3df2208c59908ee19d4aaa84130bf217d420885350b6a335c651848d282e3c82246c4410d123c6a209c4772aaa1ae43b792390cf219f4aa085e6882317e42fa95570822104c7828f1b0d121232209c41327123d2c7258689240d104e423883b10aa21b42098b191cbd1046aab85f51ea23e0c73284111d75555e2fc954daa9a3d442168f20aaab1dbca9b850f08ce08faaa0c76f09aa11dc00b899b07d655049939355246e00940eb851108ce2fa2aa8d4c90ef248a437b841b0bcd553e244923f197d553621784411e0955262bb80e703ae16daaa3c5d70bb60fecaa14bfb99862fec64e55458b3a32e20bfc17f0059131626286f72495550e1e3846d08e6) (q (ReplayFast.packedGroup 6 0x36ee05993f49b6319dc0a34da3857202441584d75883e48a26aec2711a9f17cc6ea4d4384e20dea204c675081134fe3cc86f30e1934f606982d69a77035433a8495245134b6379850e9a5307ec2a885ac917f124491f47318f323ca2349c731117e1a4a692c6ff1ee9348e14f926c8d2f13ac34b4d218c02538a68fc6530a7610a204bc09708c6109268ec6ab0565346e2eb85cf0c71108e29d84229a33095c9698065245d344e0228061050a02023fdc7fb08be216c008801329d61012681c45f080922e602a850128f612d234bc6b90a6a1342332c24105ad028e06381f9073e167c8228f71106a4f8441988c1106a219c3e582ed0f16080c34b8669018e17a422d80f50c8e028c33288b9262133ce99d80f2918b12144624bef8ade334c3eb8bef056133b61b8933e99a705bc1ba819a9983004c0219360992b4c340434c898a6a2dda005c00b23e9321e2d293c698f3175c2e7863e98ef4e640b78673104a11dc3ef810f014235c2626c4950d5530461768483154d30161c082ae838f079c28640f9808a4cf2079c0f3038e03e25edc3a302961f9a5d1c1e31aba099c7194b3383be0da258ec78102e2156c71a4b1b818e3dba424c43510912c461b8933f02de50ea587c79b2a952c363cd83bc948b1e7c1de432b8e464a82193c487064d0ca63be8a44859708cc194832b039e1d541654b0184be09847e24aa195424402578c6f50e19111e223844520712a7e08d9316953717b4114433d85b60cf254ac62f0c6a179a2f1c76706d108ee11d8da28ba317442f186e29517176c2e986388dab110436a4a378be617b48c54a318886113c87e4a0b868e32524f3c5d528d1273e1118fba939b22846658cea93870eb43ce86770ef1262e31b8e3a91c30eac0a88f2310e31bd419b486d86060cca3e1c5f726291f0697586a28f4312449f84087810e0ac43d0831900b11e8604392f8822b117c70040879c7e3a740438dbb022a03a46ba87c10f420eb41d494f91e063c7c21e864703c6352c1e487ed0d16203c4238f191c62301477e84551c01045608a87c19d3a078c12e8e3e8f430eb41d494f91e063c7c0438dbb087a3a740f183ab074e1e8416d823318051e861d683a929f23c0c78f80871b7610f43238e9d022a0b9471f83c98be2381c6a54115810e36ec1d683a929f23c0c78f8e3f1a9600e43e087f4810f3c7c1d683a929f23c0c32383c91d3a078c05082ad022a3bdc71f80591d7a09742f882290fda1fdc08987a10f8610e42178f131e1206cc28a8d7500661f9478686b3010d1f0e74e81e304ba3c7c2f882290fe222ec1d483a71b321994171872d0e5e3c4c0d9950d06ea30d23d0ce9d03c638fc12e82ad1dee3c7c2f882290fe222ec1d683a929f23c0c32387a1174619923d0ce9d03c638fc12e82ad1dee028478f8059075a0ea4a7c8f0304620e9c21c842f1e263c240d98bdb0a2a0a1a043c11b010e4c5a36ac3d5208e110c21f904e8d8f42b427284db239d0cf619e823322011ab65808cf90ace33ca22bc4570a0232b22e4c48525fd165e763822a898b1e7c351448d82f608342bd81bc88cf1bcc28543cb8daa1b1c2f34341a5d61aa211fc3152499060e1a08477030608fc1e584138a7e17e42db85b503aa1e6420986b909de1b8a1e5c183068208fc2bb8e88847f060c11f821789ea3a220c1c2170b3e166c0c18cae847f167c10b859b08ee0d042de8c790ea607243a685b70f8616d41088b0f0f321e743c98a8b1a42347c69182ed06960ddc1e583b8830708fc10b859f1936173410b955724fa060a11fc477068221ac10b87530b3e07340e4874d0b3a08fc2eb846715de11dc1a0853f0b7a085c3a9859f039a07243a6848d097a32ac65b8ed918b1123623b83410a7e16f410b87530b3e07340e4874d0b3a31dc68e83771db2344c2bb85b51a361e741a587a11a310f2e470934a847f11dc1a0886b0a7e16f410b87530b3e07340e4874d0b3a08fc35b86b9091a31dc58684c50aee0f2a262cd1d1db2344a246c217098908fe23b83410a7e16f410b87530b3e07340e4874d0b3a08fc1068467091a273c4ee8929131612f476c89cc891b11dc2ce874d039207342cf8753042e0d0423383d30a7e53242f3848d0aee12f44368ce48a7f1e4c2bc85b4891b11dc2ce874d039207342cf8753042e0d04233823f0b7a1b8c3cc85b50a6a1234aa68c6919da3b64671448d86821e64106821103b6085c2cf85970b3a2c345058aff0de612243bc86711621119e11f820d03aa16f404284130aee1b8c9c98d1318ee347476c8b0c882715143ae85b4810b15e4042423fa46e16dc73f87410aee1b8a0c1c23f0a7e3c820bfc18302fd104602193c4868316642cf8217196108fe22484411b79085e23b82170bea1a9410b85f50bf20d04208859919ae08fc651848d08261ab211fc217068216644e14217842e1d7c233923908ee0d04208823f0ec21664aa385c91356179c20d922901aa3aea2e4c477042e1d7c23392390822551c1a0823f0ec21d742cc8871097a54ec2e448718f2e1e443714467a8da0d062ce834108ce327a3d0c8e12696546a233c411042e1d7423b84670aee16dc0ea854509de21b2233c3410822085c3d087930f3a1e6411f859d0dc617e42fa955710da15ec2338d2d189a350a233c86d0a6a1d4c0e681c90e9a1674aa284130cba) (ReplayFast.packedGroup 6 0x1f9ca3393c3018e08c44a692f51229003e0b8821f11ae14bc3a8811b2966216443e80c90196003a4a1c96d125a24c61e783d30a1a0bdc4988525125e278c0eb81df072e5142498c3cf24721dbc1e883d30a1a079c23a81df0ece152485e854b13f224c44f889db1286225c4418533253e26024b6c92d124b24944d2496782620c6a4afc3cf07a20f4c4af49638a2e26924afd1e70a0247623d7c7af057125668df85012371254628d89a69287148410089e50b1227245008479290524962c28924927f0c24771951b06e24dac4c14937881a49da499c3cf07a62b5c4af492da17a148c4dc49278e221e0439a492184ee353a3d7c7af06320c541e6892120e6059c8b84921924241c48298d5d20bd24866bf816721a91ebe1e987af09b2139418c831520e91ebe1e683d306320c5483984db22e91abe02085f308661ebc35747ff8be63bd217fc6f506690a6608d835105fe1ffc14c4919836e497225dc59d0b3612ea1dfc3bf12a124462f994a4921f009c00c8e20921b00cc2f88e070455242e068933891fb0c0419a83330ece2cca47cc74509f922ae37a898a8f2b49641ef476b9baa323a387c3cf07a219d4248846c8ba30dd463b4393925a25c449943098612518c4c4430993120c241c683c1125e14945878930861326242e883090a961c3c3ca83cf07a60f041c9896d13f62b5c28d89ec87270e2c87788ab06ea0e4c4b1921f209e4b8c49f89d900e60bac7e34393915605bc1d083c1071607dc2cf80c711f2259c1c9921f209e1ecc4a189f70f8a01cc241876a91f307dc2408ce90ce6226414987d9056a23c60508cd291570f049ea81f721de25d44ac897b018e487c8278481126e25fc95a8ce88f2b4f5418481f70a9643bc1e883d30746052c1c583c10f2a22ac4ba897b0b3e031c2408ce9112e1ecc0b6817112ee15243ae954a9157152c87789a102de052c1d181f70b3e031c3d981d30fae2094669939911470284a974795871607dc4ef898313f6167c063816f17b6228c9528a4513fd1c3e6e1898887270f3c1e9814b029a259c56b89e886130c241e0891486132434478839312320c246e1892086130c249ea88fd0ce60a4c98d838b03b24efa184d0ef06110e4e1c98b0f12390e4e3c4854b121a23c40fd90ef121611fc2d6889f0cd2167c1e783d327aa23f41d0839311561bac37488f915ae243a1c9c3d107a61c3c3898717124224443ca839326161522486d0ff0a4a24722e8c9890ba2249c0f289150a421b644864927923a079429289148ba326242e88926964b2c944fc878913f92c963c1878513ed17462e889f3879a0f4c4e5c13f09f91746958879b072a17424e3d1ef238e271621a91e0924f26240138019017a249a4b8c97113f526f61ba8b2492e315444f94927a1de0f341e8842b137a249c8d889c709064f5489f89711396445c0f289c4a22f16a42b39116a3630f341e8842b07821e7c92f89c508ee4f544b8913f274e272a89fc3930571445e1ba849f071646c2807c9ef12f60dd4807492d925a156c2b389ee925b24bc2a7892ca22b029c66950f1852619ca157c29b055d42e62bd90b8a1df1a041e783d101be11d2875c6f51c7543960ef81d7037942f63799238a17305eca0949e58a4a146c85c89e50de6278285cc51b2472278285bc0df245942b618088708f83172c2eb862b0f8105d60ba813903792e96242865d1749413e1c58a449d434874a084df19be23a82346d4391dc5197e346867286830d0404180d31f9e018c32f921d23f6413a32fd4110cbe0b5a302c6050b29413e926831505710d061a0808297670b7c5144a2b94562ecc16e8a5e965f2d341708b2c94332cbc50c50398f3a4c92818cb6705ca2cb2660c5a9148d2f7624a86a48683018c5ef91fb19822f741e790392062413c20285cb0bae291c53784970f3a0d02827cf2f148d40e65ee83c1148e2f741e0903905be1eac73d5039965a40c66608ccb1ba9402e797945899832f74031922b23f633040404f4f889e10dc7a74feb8ace07ec9634fbf8f321c327ddcfbb201600ec8754fbb807201048184f758c2a1bcc7454f6f8caa0d7c1554bdd9ede2f74083947514dd3dc603194569edf018c5ee8465092a1e5c70086a297bb2f74a3f8a6e97bb1e5c353867517b933065018cc09903084473f4b4f86220c6a597cb4f05c22cba070ca1b01c1301614d8c0498ab0e5c0e04b258efe159c6404adf9fd62c9456f837718a92c961b88b249e335044a138f1885530aa433d93389e97054c2d281271dee48da791c1d90ec248ba78fc43523253c6635582d29e271e649aa4f0d853e0ac2784c4e51a9d3c0e26081531a593bf635c84d09aeb03646ba4a2d944e28b487885e921dd39a677e868f1cd13bf68e4868d23a93bde3af850e9d8f08440874a85a8221aaa324d1b723650a5e9f48a84847b088c03183cf00864e8a003c2bd0c9208f400382969c6b110421791c29bab375413f8e349bab3b1c6ea90bc9d8f099471a4d238a6a164263dcc7b216e09a48774c7b84ea097488a4bbb977609d412e9116977743d413490b894d711f463d4a358bba348a473c8e714d628d2515c2e705b628aa535c2dd05b629aa51aca3505ce2eea75ec303249907760ee831a9d7711f45ba438d871a4b2a74ec2750dcd38fe06a80cf084d38d66ea90b504d243926eac2751f7d)))) (q (q (ReplayFast.packedGroup 6 0xc841cb88ee86431c4c10383a30b3205bc6748567112e222c40f87b306420d62191c3a3044a0884111917322460c8c8884021929200844c294a30446088416881d9288d00861a9820501c616644a489350442088c44a892905da0d44484802129460b443b78667017e4eb4192896086a3252444a892905da0894111912706a2446a494c951136122564a48353112a08941108223294649c4168876927e625f2489c9350442088c93889d6912b081449a822505da0d54999802112e622544e885510a9e24a494289dc80432c6c010845113350d56111836f05610d4e4998949126a274c4a889f50cd2167c1128221044647cca5182d1122611fc3b787610ed202fc0f081d9275a0db44b28979064a4a0c4c6432587460894110822305da1e2c101912722364414191c35306aa0c8c192929492a308841119270929b031c853447f9266252449a894d08fe244a4a6c933129224d4245848313a5242669a933308ff11fc484494b83fe0d1c4434749818e1d224a1c3490c3e221a130d011200e09847c742d983ce0b6249fc75d264924f61a390be926b037c34089ce926725248f994a304425044111927105a207643b09480804b0094a57493184460ac2497c1fd00e605aa44ac18511290d9e1128223070a0d9a496c92d09b2136c83c492da0fe13948c347498f0e429a39dc39b25d11ce639d87490e7124ae5428df6924b1a04a13491d8be606d248cc60f050a4b8248ac0d52981243e0d9890581264dc2481ccdb28522bda47ac5f30bd64342476c7811e560eca473c00f0e461c9c9594895844a088c394836c911b239c5094889a032451c227915c910f1e2c7b548858f2e4c1a3f3c66b0fcd21665808aa0903722549c388ec8fcf08c416447718dea0ce2387c0d10d4d1abe0688d3c894f19d435143d39b621a8a1e8c20901722eb21e7c76f08e90f36069866487870a4c17b8ff2877f0e04180831a87270e0ca0740c986963b8a00ccb991131003e1e683cf07a20f4c007801915ae48e428690bd0ebe1d9c0eb85b90a8203241e189e509fa129c36f831907260efc8c48d7f21c5129e1e9800f079a03241e189cb13c90f0e29080c9879e0f4c00c850d03ae003c91c875f0b7242f44fc852301920f0c36f89fa8787003c1e983cd00320f3c28681d724721d7c2dc90bd13f2148c06484fd062e04c41e887670a82077c396877b13e60e4c497831903ea0da48074309a156426c26d91cc80570ba410d40218cd2304200cc00f12a200844f48019291627cc4f5852313c100660078951004227a40f28989079a0f441e9892b0032135427e86d913d61b7c18c8317069627b41bb917722f245bc8bf90d70d5e45f200cc0211256003c01583cd00320f4c4f08143026a42ac84d802789ae4262010c0210db2258a010c51d1371003e01089a70a3626b4007830929261c3c01089a7004e006448780bd031242e44d4899d124a0f0c4d0430980420c244d343c387a20f4c253840d078613948504021804206244b687e68dcb44ac897843522711766216912e80431f9c007885924721d7c0138019017a4a8c4c483cf07a614340eb8ad7217a0efc0f381450ede24cc05092372926040c496802126d61b9440d87df0a962494017896e804342f43b883cf07a62b5c01085d904b20a2c1e783d315ae00842ec8259217a1dc449a91371f8a4404137893c90b30f3c1e9850d03ae48e43b7875f217a2b5c0078021004e176400c80bd055a4ce412c8859246e524c48c87710516246c49e4859a4721d9c1e883d3079e14340ef85490732164241bd0c106f644aa3f3d0bd12050a6635982988f5f1264251864381aa11d2065c781214d003e00780cb1359003e28d800e8a5f0ae4159837f055514063c582e30d31032e065800e87870f341e783d107a62562065c30912c626742bb84d529261c3c4d489251342241420680a701950c2628e89b90f32258c26a85830aee26744d489bb136a249432e895f081a26848778f291296190c48240cb879e0f441e9903b0a0240fa007c00f133903264f289e2801f0f3c4d392390ede0f441e9850d03ce11d40ef87670a9224cc1d18145217a2b5c3d7854b07860f3406480cb164a24b4498818903ea164418489f913e2276c4fe84851a52103444b8fbb1106003a184c18907a20f4c2a482f70a4a27544fb86691ca22212065c9a712da269c4968859134e1ebc064892d24721d7c1e783d30a1a075c91b81e7028a1dbc49990bd0a9614bc3f381f508ee0e8c1e183cd07a210347dd800f1112223443288372786032c1a2893f1295032e500895313fa4d141bb83088193269c1e783d30a1a075c064892d24721d7c91b847729261ebc4a189330746079c0a2876f217a2b5c2a581f50a5e1f9c06588598b0626923f3c3cf07a614340ef83d124721d9c2a489a881970f341e8840d1f76032a297c3cf24721dbc1e883d30a1a079c23a89a0819705c42cd83c3001e22244468865106e1f9c9e180c711ea24749de893e81931ebc4d3894303120f3c91c876f07a20f4c28681e708ea077c3b3854912660e8c0a290bd0a960f0c1e6858d09aa07d406489f913e2276c23c840d1f76003c444888310ca225c9e185ad12a61e3418440c9828a0f341e8852513de27542068fbb019211dc23e935b122903260b8859b03ea0e8c1e1800f110e2224446881910ca) (ReplayFast.packedGroup 6 0x274a41fc1e10b5707640de448f835e069c0f843db8b561384247883f07b540fe0ad81f0861f0c3c2f34ddb808217cc13a8ddaa077149453f50258b960962807c20f021d1e6e52283bd0f3618e25e7cbb106962f3a7f9c42d06f53fa672d86a89f8f30dc12c4121824200b208cd0c9219e433408c90049f8345ac8ae901f023245a27ddc1db03da043a7c5d47f0f5619027b5c2a30cb115064eb85409ed31d7c3b786a694ef29dc1708c5c9ecb25ec2864f5f8de6492a0cfc647033d3d6e17482df177d239e86f913104ba442a256c26504e242ea09bca2914ba0b6c50b401f803a007c00d862b11cd046608c818f006e12b409b4f55874e1e7c43c4181830205f40164f4184e62452284c50927d53cce2db85b503ae5252795c4ef1d113ca619f834b184928be8258a2f22ba10b48a74f27892a48fa785c151025d3bd63cb8637260d3b7e06c80cf094101fea53807e9da72754a354eaf88361c94a6f8474854f0a9c0c0939c9d1f15dc073875f0b7139562f98f329ca301a403281f09c9f0784948920d0cf211ca717c27b1a9d38860d081f09c270d146094e07884e109432985449bab1dbc30a847f080937266e4816902ca41526e4cfaf02ce3e6a6d5c6e31b2e1ad435b869d0d3e1dd26cbcf8b0dc5364627a92dc8b4f17c411445a18b42169a509c5a1142527862d089e08f8316843e040e18b420382470c5a111c136162d0920e9aeb16847f44a1b8b42286a35ec5a10d7935762d091f49a6b16848fe4d338b424c8a694c5a12579132e2d084ca90f3168443c46bf8b421afa546c5a11519341e2d09442933b16844ce41278b42049a647c5a1278131de2d092a69677168459d4c378b424b7a4c1c5a1130525fe2d09242916316844bf47798b4222c23bac5a10ef107c62d081f08a5714ac4e087748e6b1dec39a4c1183f20dc4a9692f2963f16842d38404960b2c7c5824bdb8db251625ccc061050a4d5a3dfc3771115173e92d9254845f1efc11745a58bae173c31e45a18b4252b436c8b988b4316842d281ee974b146c62e4ba389b235fa5ccc5a10b4a51625cbc44f06f52cce26c8d4e895b211c43984ac8227044c54f4b258c1e18f258ecb1d19b52af62a78abc946b28d457e4b1d8a36333258dc33f18412c1658d8b0b0a9e2c1258dc5510ace341a580c56304352b6e063866f05c20b1a56bc27904ee3c5a550d3ab13161a9a54ac7910d4d2a262bc8c3694a319f433c89fe946b2b6c5704a1380864c8a500c563111527fe36b86c90bcd27f63c889bb0d4d27ee658851b195927e6228914e93ef197448349238ab6248a4fac1f70ade445224fc4bd0a19009624f802493e742a449b45a780d6169a4f8c0a7250127be0c2872907024b3a4f6c4290ca61d1a4f5c0dd005927a615189ad8dba179a4b4c0bb016625ea2bec4bd01ce15f4977492382e214c47708ee2922b11041bd48e78c62239c4eb8186892f10d41bd4355814204c4047811f03420d549f7849703aa245431b828724ea047c0d0926103be5164279850c897f19bc25f43558c6e077c0b6807112f20a144d687ab06662614491835512620dbc0fc81950fb61f643ea882f2a363b4c4b449e58aee16e40eb80e693c7158c5d241c1873607024f0c60f044217d4385924323ea19542f34629a9761e9c4578523296d189e31485bf0c4d1f063089024801f003c3e049df801e50524eec00f146903e600780f893b7003c54a43cb801e0f2a208c00f082127660078d3293af003ca6449d5801e50ca0bfc00f02fd274e0078fc082ef003c0bb41b9801e06e20f5c00f03d527460078e8e939f003c88649cb801e47124e4c00f2701270e00792b2902f003c40b49bb801e54f24dcc00f29b126d60079508935b003ca9043c7801e0f1a4d4c00f1b2d269e007948e934b003c6c849a1801e51ba4cec00f24dd266e00792c4931b003c9bd498b801e4baa4c4c00f24d9260e0078daa9303003c945497f801e48d24bec00f244125ee007922292f3003c90c402d801e00b22f3c00f0bcd1ac616782b282931ac40a44977844a088417f435984060d6249bc557126d1406335850092eb0ddc58e400b83c6002a36ac4770da923be12e8b00873b01041ce48958122542a2f2c5e511dd1bbe3778894861b179418644b989722e8a332c6770cc925ce2f6937492e3080c822496f8b42270a436c15110d925b62489286928b1e344a24385870a2e5a4b2c6791ae9258e0c18e1292c3060c757495f83063c2a4acc1831b09254e0c18f5e92a3060c7ad494983063b7a49ac1831c9d24ce0c18dc89253060c7b2491f83063d0248bc1831ea9244e0c18f269213003c15d802125f523fe1d18e5483330dd40cc421f83f63da20a4c21f029123ee1ea8a8891ef2944a53474b83ea1d2a477c6f929a922562eb9250907b158c41e430d8df20c32309c61326111ece19f8e2e8e3b216485990c104d63eb224fc397126111fe06a922886db01cc078435985c20ee21aac34b067e25a21a9c5d30bb618f21a8c55921610c963c9871c86471e749354321890e02fe91285ac8043252411082231bee00844a489351266254424f402192920d4c01091f308fe244c2408951122d00861a9894900420894110822323e6528c93882d10ede199c3b08769122e02fc0f081d9275a0db4941878911fe081c47d88f70b320d541918399123e)) (q (ReplayFast.packedGroup 6 0x3aca44ad10f21ce097489c46c1825207c21b4c3d1017228043cb862b0c621b041d6867725ea4cec35391f91d6a0da482246c1a62e313450092d307a218c405c87ab216a41fc158889508ee1b041518ab3221122563cb89310d4e4fbc4c586bb112941fe1e880b90f560dbc83f847722134a7c5b2888b169941fe1e882ad0f2e3c9c50092d3261e02c43d586a7284e3acc83f8b2c989b0f443cb81030d4e19c450086c107a202c43cb8f2702061a9ca138a0125a64c3c3d582ad189a0084759907fa0fe28bc15e910b221e11048844c4d87a21e5c08186a70ce23ae450046c192623ae21e8ca01262a0434084869f26460f442fb885b05720acc976863f00264bd47b7887887a31eac98a8a01021a4c8c474922b092a11dc5d78dd9267e4cd498e83d10d823134582cb0519454cfe500931526464b4c99ed0b5148d4c8e3d592f714024c5408694af175e1a7c0848c8d26464cee14f9334a64748e450092d30f560acc6268eb29d7318ac4ff425f83c6097c1328e329b5f3ae42278daea62b4c5498bc7ab25ed4c565008da7262a2802882d10503c54c563d582b3189a246497a8eb2989b31fc6268f1c91cf239c8954a01a432280460592869403280415c52878a56291a712cab516d60ddc5a64a01870238943528477250e02e490c87ab0a562acc50052879816389690c87ab11d238927eecfd3089e3f72712ce251c2a524490c8a4715b24874a834e258f5648644748e249d674a1c62b4e2597ba486471294ab11224b8499a829f0d82172ca588f1d23e92b667598ad898f744c4895844320292ace63d8ab29c4b4864702c76b148d31ee702837706e22d2a559cac31c4a2aca5ddcbb9177610b463d4d318ad615bc698531182fa2632183c30706c94c263c093908d1b336c57b8c610d1a4c22812d0250baa1734a7350259b72004c00d902510b54c2e3c0934b11c94c2657b939918810da600f90fe861f0a8c187836886570caca7c52ff92f6143a582c5a928b24fdc97f854b160a12f42a152ff8b523cfc97dc88b146a0ddc97cc371188d47664c591d89fdb040c3874f939fda3e4c21a8f989fdb113c21b8feca5cb02641554b178b522c5c97252f389fa049c09552ef8a42268a975c5630ace2bb2575c5630aca2baa0dcd4f3072e06e2974cf6f056500663bf80190b594b9e3cb8fe8a5cb148435641eb83d61dd2971c24125e94b7e93a860d19d6100291ad23519d54b3e5cc8ceb0d414b16182898aa57f041c07f81f098d331a43ba400f8f2e003a95ec23103c601849f78e50a16b21648608faf04ce42d27dec7910e8d173e21a85ce91df19dc5d5485990b223bc13982711f79441674d825d1c6d239e86c825d2211026e04d8424895b239c2569104a56b394412a52b3815e02d401652b18ed21d1a09ec139027a00b28b9c76722e5198e35d898a87b317bc1ec8662845f00e411752a7808a2ffc0a152a58462094c61bc1e3186d4a86884826f1fa5020663b8080a53f2dac5b28567156908ee11d805886770eac4be802d03e204a419d5295a15207c2886c17f287d30365ac834318192a7654e910c967f2d4c19f8b3ea5232dfc28d8b88a5171de40a1503f98ee40fa119c233223114ae29594709b0b361492785e69feb00fc7fa51cd82a64732448c67711214a1e5e08b5b067a303a942d0cb229241a47849105a196441412f9130a50310bc82152778b96175c371526f869a0d1c5744a9fa5ce2a7a92ec97b24b949b6049853d084949764be8700a4b70d341a38c64a4ab146c64f4c8d9aba270a503cc8d140d490e3cb800f0d4619c44ff523f96ca146c5b052398db23a2291ad275114148b66518ca915da159c651933318ad489693a94fc940323a45a68b5b16d628045b247018c161c02195c32b16ad046608c9050a4470c1c4bc52218de6056a90cd4911c75240e58289028e1f1e443874ea99d520cfc1a58c16a41f493c12c51fd807e41428facca30a4a329a8f3c13f27ed382e8968e0b225d3f361428c0a8ddb1bb47e64f299e5253a28dfc101237d42960b381691f393e1e7c390a4a3c3079c98d45058a0a1dd28ecc6590bcd473e8dc8286a39b130428651c597c62faa289cb490e262e221f7c51307dd46fe07d877912f146e63078d34a36f0b3c14351b381f2016409351b18dfe26d28bcc60d249d45d63b981e90a2145ce32c89d4a27f1d9c89f516f96ca14845af513f8cb242ea891cceb28b1447e3c886a2a23b1bc412c50a9803642a288dc5430e55445e9268e568213076c0f681088a13142423481f0a22b16842035111a1fe286c0c3510d841206ea87fc10501fa07c2877d0bb0ee9095e0328256990f006c643478f8f1e34a2822c677057600841d68797139e1dd25a1c33f1685321e008904498d3321c37d85e6890312046344c07980e0d1464850e39802519463250bf8e4e179a85ec16902ce3ea27c3d2bf02ce3e1a852d2bf1f1d3ca679490bca00754548524fff9ffa400c21a8ffea17b0d1460147c18f82101285dc6fd0df2179a85cc9d70a8f05fc2a350b38ca61dd2854c02302b52e965d28c60a14307ac3a3450980d6142284dc7650eee1a8a84cce5b0d8541fe88f911d085a448283ac6ab17d141ce498879113761a8a838d08309c6468282fc33f1845414e11881e303e225f469a504b8a3a31920bbc25702ee25f40f85045803a) (q (ReplayFast.packedGroup 6 0x2c4748f1d084e3cbc2e8400b8d6208c41598c910572190411f94fd1e5e1aac21585af0016265c3708b8a93fb010476c45d18ba227f434650458aca2bf2812cb610a3a2da27fecb5928923ff46058889190a020c083902528ea2f7c15986571b72411478c507f8ea24e52822cfed25ed40960418b5928c62e6c6424ffd93922d627fac1d908e93a868ba8c689d230eac8774c91a87a41d2605cc0b2792407a464c8c90ee9302e21a8c0a955f3a84a1e42db85b632441748aae986f509c68f8774981710f480b4b43968630321b0c3611d220c425c5c29f18152d5637a89a09417282c5c58b5494170d345054b5996b2011c6d384af186d2d667938b589fdb0a7c12689fe98fb17542e6863c96b32d6463e4fcd8d564ce27e3d449095e125263ecc7d14a7294c5ad4f27a8c6020a2e8c0ff0ba21a3278fc03b1fe93b6601c803d1ff9174623b810725f6319c57085d118653abe6f5846b29f10b6e16d8ae697ab2f642928bd496f7144428581530d2d2d665828b5092ab255465147a38f4649a259bcb3716b12d465ad8c5705d2329259bc2e3166d2ae65a88b7b06ee2ae272ec377186537f6895906109be44ca4a3cb99128d08be044822e825b088c0968e71054200b2626cc4d229936ae1e384729b0b266c16b4d3ba1860dec89d4a8395062a1a698cb5b194e187c6524b8b86962e2a5cdd25b17352b2e3f189a885b72abc16d8aca99232abc16f8ac4991b07d409a856d033131368818263218930de3b58b5a981709342f343d98c8e0f62603d1c317bb35fc87a4baf806637f24efd4a313bd27762e689dc94bf15bc52f49a5973226924c4cb991311097e12f9104854f19e475740d781ae0a9a544c79315112e668f98024970f08c461b40a38906028a349c77d0d252de63c08ed896db007c72e481b85c2206a5a7c79d117d23162b288c494bf0dd490549a1a58626824ddc9311375120652f848118dd2c564df8b6e960b007c0414a6d962e34c458a4a2b860a0c6a50cca2b143122561a68a6c8d8b1b142208f1e8d8b465c216919c861f05f418744c989922252256ce7105461b12147c01f004a476209bc13705ba0b9c5d8410985ce315a00fd493003e042487584ac803f12b4084801f02aa0544147897713190a3e08484ad0f2e0a3c34e8d29075652bc15986551919007e2568109003e21c2147c4ad02121bd400f828f0c5647049b94a4b88964582500cc750ace2b8a4fec5650ac62bf237bc337258625f22f2c6f70bc922ae2ea8db8803f22ac4fe84ad02120eac37a80b901fa02c411280b712fa04140f88129131a43ac3cb869d003e1dd24fec109095a43ac4558109095a1bd43cb822507561a743ba86bf1386195415948ab895a1e5c11281090d4a1a9c31892c4895b22ac1478b6d17ba183425649c99392407c996901a939327248a4844f22c927262248443229d12fe4018861097d101e2039130897f12fc9e1829308161962473cfd704e6437a264c4c9087e11148c648ab82124894891810890db2de41a58b508def0d1c1a68c908bcb2d4c1a58b868b67437c6a79184899709d48cd43698ef616ca147c10906d202dc058828f02063f347b48495a5862722147c36902124ea405b80b10bca0a3c319898b0c5a179c4be83ab136a0a1c3af876706623da41238f27020a03f487f898d0ef205fc18d9293055a1962147c0b701624ea44be83ab0d4a0a3ca4890ff048e0cdc094898c86d304244558369295e042497182b305720e04a7c8d3b092a48941444495a5c62e64316863310da25e415290bb24ae179a1b4d4af06d218dc9214369821a1254084829125be53f21aacce10696319a084c36902121bdc26580b1016e4ea4366829113fa0e643168633020a03f414382b10bce2694151825920a600741aa8b4e8f574c3c14846f782123fb4265cc4f021113268ce918508964662203d139088244aa084c36909964ea408480b1016e101c4bd87ab0c6618b447382870462078c264875f1ed21bdc79380fd134a49d412c801d1402127c6d54a01816202dc4bd90ff020a27543b780b9013644441519172899302dc05892ff28d601b4a69898d01a613244d244cb86d21eac084930f016e02c405088e700ee040c08080fb1ed2101c525897923664bfa203c8e728b10426203810d092a1eac15986ab06d20a1c93a869f1c2a04246ec8baf275218cc473945927ee541c24f8d850ece4cec7e380110996216c2c8842b23e9101e3d58369056652bc319862d11ce101c6df945927ee47344bc82a50bce275487b440780f201dc319862d1a762db424a8b57013a101c7b4897909924bfa3d5c3690f56302c14847ab86d20a44352949106d2398c47380790f564cd414e923b28bd1eae47387ab06d22f7484d8f5d0d4a11dc03b8079020e03fca95828905720acc812825907021aac2ea9267055607c485493790b2210ac7948b048b03160460348e786d2177e31b909887a3304c19f8c6086d31eac1e8836911d10f461e883690bbe4bd4387c5f525d9177e1e892d30bbe0da499e45df8e1e040c2ef43698da60da2387cc4f06d1177e387836887a3177c1b4ca0107a24bd43078369095b17d431f43d187a21eac1b488e8861f24c4187836a87a30f442564895a34246242209198895b0da452343d194024b4c1e890b50206369c25688e7112a110450092d30f56) (ReplayFast.packedGroup 6 0x1e741e58c4d24d62cb2641c3cb292238ec7df8c8328b13efe1e594911c762b645234c8399d6413c4744b2d803e2d6c5b48b4d142e2cb455a80a70f0e0d6441a87cb1a6e11dc23e927f16b92cbe05d80b309291c3e8c6918908a2408a1e5cc830c5618c4387879d079608c40f18fbf0d3a1c244f08d5d14d20ac418a887126e6079c7e343cb8796320c387801f004a2cbc1d582ff0d76270c5188f34965f0f0497b43cb965e1c3c64192dd261e0acc315879d003e00941e582170b72076c5184b2f990618c4387879d1ffe08c47df81e30d3a27846ae8a69165e3f1c0f38f3510e13ffe641801f004a2cbc4ee8eb8965f1c3c1e0801f14321c3c1e0801f026e44ac89c8c85086a44bc7ff890f257504de09b8b2e9fff112c89a4c9196823242641c5f51905302e605912a99071c3c6418c7924561a743ce801f004a18fc7ff8f47932e183430591791e8e142c75081d70a6e16e27ffd2ed1ffe0afc8124a19943221bc7e24fff8e1e1e7431f860d0c1645e428581d709d616e2641c5f50e1e1e7491b81db1b1a21e431f486d90da0d1c1a68c829ffb357442a4895868e22527f6c67715953f1e00f802517164c6a7e0c2a32aa53eb615185e68e1f007c012870f001e3eb41188fbf03c61a745ff870914d20ac418a887123c24dca7dfc631003e0094007879723823da435392d30cc64dca597cb2f142d3eb638782bf0db245ba387ca470e1e0afa793c139130512061898da288f311e42404ebb84e209f47da49cd9142273275ac02313513ace33b89de83df07bca3b4c3d8bee527a50ec331063526fe4df8ebb14391b16362918d187a4612756c2172651061e00e81869a33346489a4e05887a464a6f4cfd702ca41f268cc57b252532462bb92ae981b17e4a5e81e4968730341a38b4298d719543954c4d96be148c5b44401a4ea100260bc7450b292ffe1118a3113fd2f7e00f92da9777007c24d4bb98c1a445242cc4730e3b03749ab4277a1963f2c13b9130857f1c7485a88591d5903ae07582bf22612d4643c85e68ec742ec19c440199d610043b1861506712cf65ad8a17090e2d92510c343069a305a50aca2106962852566cb3d068a2da24e9d3b10bcd09ae4e98acd050609ac8094a91a14a4aea535cd4f1f5929a63078d18830f006c0c38e50866b42ec19a4a61a6e64b4a518c6510caa25fa4e9d02d1f1e09bc80849cd9d6a1442495c77924c1185e922921d0a16143430b8eb48dab17d459245d9939a0944665825302ae493a184c3c708d9009e855830909c6009a265cca918ae0ddc57644af98ce31842a78c5e888f411c36a844688f312bc243847914c112be5358a68888f111c8e98449206908fe0bf809a80ff31ac28e8c7280f737a4518400b8106002c1d683a7003e29bc00583ab074e4bdc74d400b801601ec8fd808300fe040463b81a109f64a9a03dc08328c601ec00591fb010601fc0808c7703421b64953407b8106007c320807f001647ec11f810118ee068403d423f80fe002c041810123f631dc0d092a70db201fc0058083020247ec63b81a1254e1354021801f095e190411f9463173508fe648912a80ff002ca4c807f0016020c0818c81047d01ee041800b003e040c02184af16a229bc6fb807b12560ab45dd8b671c36192211fc07f047e002c04191fb00c6017c54b810128ea020c00f84ca847f01fc0058083020247ec63b800b23f6018c02f8a970106040c07d801f008612bc5ef85d90b4a17d46d59285047e25522ecc01f247e0f3c6268bb9088210fc11f846f294e19e40b0916a847f47fc11f899280ff3c9c03f89d3001647ec041801f020604042ec49d38106002c00f91fb00c6010ca248a6f1522321a2ecca6f246e1d84643407f80165264041800b020247ec63b80630206010c2578bff28922e6c70292370b6e1d7c3b0807f13a649b48958fc7226217647594e05803e1904702407b8016010c14d807a9ee324c40d894368a8b275c2a24ed9835a06940f84e9987560494a0e4e878ef23a1a745c76f227d3a1e092831a8d830ab418d4125824a1b02648c76b1817353c8604af18f322bc25accfff200610f42279094962733fc28e8d0c93f32c4c80b89f922952c4e589844b089a407a589d16b089e4072444cc0b111128c68768a31201912ae2f594b7007612aa1bfc37f29f1193e32790b2954b035480748c9a84e232252bc27f04e243ea48cce991d1619f423f44cba47e2e941748e86879f495465140818996437a005c0812472002a040c08300163dc4582808128ae51245ff83ce88533f0483743cfa962173402f93ed079e10a4213849f20150f3ea5885cd00be4fb407f8047079e54ac15c8db907020eb464392bf0ec254740c343cf89320f3c52740819232020c5898fbb0016011c10880809233002c0238da7095e3812218c91914ae10c480f4a57889210bc80c4919a036455c21e91648ba30e0452b44318862457211fc4791549002e7fe8083160a002ca3f8a6f00162f7c041823f1a7a19ec33f89fe847f002c7fe808316b21ac49b6952b189e08fc97089190de23efc1a0808326723244149947f01064bdc2e8423f81061ac499c800b17be3fb2005cffd01062c14a318a6f0572020ca318b59001634f4495876f1e3a23a418a833480172d647fe83410566324414f82b907020a4c627952b0106518c582944917be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47164f5806308e94706031941e94ef29dc5e34b4796b62d1c55a8a1714be2daa825cafd16262bb2615d04b18b907de5b58b5f0aa62d8a0cbc1f7014e065a5ecc07525aa30aa5e9c4bd120528fe1088a3e962715bc2ab8af480ff01fc589851d17b12c4e5e9807f803e2c4c171807e9483084406a8493022118463088a40a36b318c57c8cd112ea337a06bc0d700593eb634582f28f4753e46f583890f4531ae00f89548d7f1afc63587749d173eb47454e119c221892297d00f019e14ba8d9cdeb056146b62e68daa9d8717c49a18d4a8c9319247614fe186320ae24c8c99121d93e4e7c98fe0a34b007c24c5133a39e0a424e3c9c722654686110806d0059466e57c8af7090a2bb23b6c7650ed946662258910a2cf2d948b38cd8a2eb51cc89c91a304ea439a04dc53d013540ae815843d238545ce00f8477252e25528b3c61f19ad38564c68e14a2a72d9c32e8b6a88af459c8a9845722b545768a78d4f21a52e165c28b6f0cba2e22097c1e7025e27aa5c0c55b0ace2e02151c2a3056144fe21f914e9f3311047cc4fa788963e9a7f0cfe71fc210f47c84a5794ae452247ac8f5218a17b48a644c18046130497f44098f2e102275dc2412821345e68b914a94d729ac7e44d179a9e433a169d31b04ae0b4a204c4090d51295e272906891cf16642ce859f1a2d09de13b8ebb11cd020689f8a57010144fe8b190cb04f244c2593d423164e3442888cb8704b1351e2708d4e861f008c18782aa81e3080ca4480f0812b0aac972809525292c9ea118b270aca351a7e0cdbb1f1d2ea67d0909104f6415a4bbc347175110464bb89fe800f09a400343619cfa104204cc09906c136165cc8d848bb71c9c7e0400f8bb6003a4eecb9913b904861128120a1c7152c223498f804a007c4c749b1804a007c4d850bb805246ca0bbc22102ed414e75490e296f3041488847dd83ee1f721edc43f07b527b6110905293d3024c4f6436786ce27a24cdc1ff16f114263b9850885b30c1485d833913360b62791c3bd1e460eea899d1c706f643e27d2c3ab26b12ade0b381691f491be61208cea8baf175c37c9372930708c40f189828d5b2adc3564b35868e2ef2595cb3506962caa891d0d71afe45da881d2ff12f6440a282d0bb102d13b627685049e672bdc28d8af284a3487485b825081bb48c466580dc924712944914ee79dce13a47994ee78a1614343af8ee6a16b090c85a49a9848626a263bd275246228020d5c9a904b1068e0d581a318ed3bc600a8ef097e72fcc4cb511594e2315c1768ca4a21f0ddca4b8baaa03305fc80c5109853a2422882c06308c9440e3af8536a1f702c44bd84589a834fd4a8c92fe97c72f8c54c82e51a81261601089b105c62612208c0251c2e10427e7c06327cd3b3ea698989a6322622201cfcf01b6037c2014989931249d42e58ecea1ef13ac74150f5a5363f225f3cae10ab2317a5f1d1c517c62f9a877c0fd28a5393e0588a4e8b5711cc72785aa950b2a14a7c490992120b4285ac2cf135131be63792010912121453d50b39312332a282c6bd0a0942ae6338cdf05c62f427b2cf65132d3dfea088d3d093928965128f7f14fa0ba452e4f9ba63237ac85b4a4998b632fc1768a74932700d401f8f9a92ab264c4aa848514913c9e05980bb00592bae11881e31e4d289650b8b4d05da2d9a500ce57248a534a237caeb14010376237846d01ba28927bfc2eb05ce318a4c4d31924ea26247bf82d097af2f5c997916097af2f5c80b843f2035428611881e29e873d0c865916304f63f2a245c91b09153976867837b229528d651a90a11cba0d3c1ba8a349757318c66f837715f1094666582511756019423a448b942e2d9c2458b6493d703644f5502f98ae42ac5764c6fa40a32925b9d4e5093905860b08c6e958319ac5604537a05e143a282d4090a6e14145b948ed86e623b2855c371187d42a65408cdf090632da852ca810912337a5b9c6bd099d2ade55b856d0ad62dca55bcac30ad22ada850d2f918cd40d681a895aa12b1d7c84a509b8c3e1a52536c61f24f5150e0bd85428d5b29b4356509980224caa84ac7670ede31a2823c0a701e540d64638694a01b00ec806502f8ece1dbc3b98c68a05b132c916502b886e113c8f640e18462078c0d781a71ca2038280fc65324f903860d781a701c1407600f84a7894e1a9280cc9d70a91404e220842f2349129e253849a9f5b106c85d4421884200b24e9cc8f1f5a274a808d139225643045cb901497eb39f4a5a4b1f8b4207c458f80d9005926ee3c889bb0d4d28563c8900a93a7323c4e94345868a2fd244ac8951429402e00f80252141400e5388c5705c22f02637c46303e12c6e58d8c6e9fff319c19f8c189f8f0d1c1a18bf498d70d8c635406f82ae01ba7dfd1a7235a10d48da4f8f83664dc2037c0dd00dd3dee3528f7b0989320e7ee8f8e95d3535c6304ad1869629fa403c80715a20d1457440198ac60062596caf7162b149457d470f8e1e2c54226844f23412c56817844b205526fe4df8b1495b346141bd90de957b159c55e43cb850e0f2a50cc52519b50f2e50c83cb292238ec59683c1173528661e594911c763d7456c801f165a1e741e0896f0d4604dc2ec8a19144a265c642926b1cf92cb61e594911c764a1a56cc3cb292238ec64183c117360f2ca488f5d190625bc1e08e3b15b2) (ReplayFast.packedGroup 6 0x1c7c4bf93f693a3437421a90e68e3f1db422e858925ba028402c81af034e02cc33a839b12621c7c38d8d1f13a207c423a89691771274606f8d9288bb19d43c8845d073624c43a381c10bea26044f4860d107e11d23b6c791003e0e6c4988a13261a1db43a3900b13a20ae405d81a9034234cc4fb4a13836637424fbc5f513cf4bb41e549c7803e06bc0d392b514260f2a483c9d11eb9231e2ce859b19f501be037849c918b0a24005411d823a43fa413c039299e358a3d1c25b001614aa3b1c00b00ae0a22321cd29244116de0d9892a8b2f16dc2dc879d09390c8e24c8323093912665dd84988b1f0a14a08454785d20d1c1dc45098cd211ec4fb40f5920e20d43e588671c9a03d2280c07700150dfe005810c852b002c088423b874e0eac47441ef92fe3ff2054c03b01524eda0adc9fd1e3d01fe0058079047618d442d823b28fe0a5403f8c5681570b8c413850080ff01fc14a83cf052a02ac0ad8477001608eca3f807f050a186c67581ef28222c6c1bf850905fe0dbc5f64509803e417a1bfc33f17250bfe1718501118e4cda14ac37f02b6040c17f808729f63d3c14a8dc48157056c081800b047618bc055837f17fe021c6da94fb086e3b6a1bfd52302b502ae0ad8103056607bc05582ff0eee53ec32142ff801608ec3178bfe81570bfc0ad81ef08aa040c071811506fe408c8c18039015646321bfd40300150bfe0f7800b050a08eca3f90c1003e5044a3c41ef82b601fc8d2415b80fe08ec1bf8e0102b64d6c1599075152e0f3a0adc23b0e12151c005807f00f21b640ad8f711a8207ba0adc23b0db2040407d80a1001601fc03b805902b6049c284898c82b7002c050805901f608ec31a86d90da61c2c384854702020dfc317807f00ee01e412d801f02b600a409289ff0636193c80c858f12aa240c4e3415b801608ec317837f1ebe165c00580a100b208ec14286d9020201fc03b807905fe056c50d85090059165e0058077044a26322a3c0fb25990dfe005823b0c6a01dc03c80d506fe028408087090a8e008c01490bb25fe1a843648daa8a8f08ec1bf800b0a8e25e4528939a8a8f08ec03f86d90a134bbc4d5437f801608ec7dd850906fd14be5ab82b28a1300a4384870b0a1211fc6ae864f13b514260148a5086ff002c11d862f295e25e44b289fe86bf44ac48890c0847708ec0058285003e01fc1af84992822041c07f81031b4e2a2c68d807700f22fb4159852f0a12118404e8deb29f600b40a7925d06fd142622a80e30c86051c284452f80160a1400f807f06be1264a088103047611546d380e3022a3c74a3187630a1344e489590c1202a44bc02080aa8477002c142801f00fe0d7c24c94110206369c4f382b30a1208ec96794631d5108eea0886430ec2051ca2688890475142604e8db886ff0dfc3d1435f9b4e01fc005828504b6007c1af85091c022554898919d2216461486f918f0bde016c30380410b2e0af489086ab0d8a0dea284c35f1b4e007c54589e700160a1403b807904b6504406a85470d42467c0a3847f221a14243b183a721f614ba284cc7f0992040405894c30a124bfa3b1c01f28f1151e12d8473028e467a1afc07f00160a1403c861b06be504406a8c930a8e5444239876f0cce1d840a3944d0ec6125419c809326b51d8e00f85811e5230c446288068a8f0d7c06a800b050a504400f8a8b13ce01dc35092cf1d520e9c297820f250626343b0815308fe053c93c435f9b4e007c54589e700fe002c14280771c0217d431c860b28c60d7c2a380fb020226341568ee91d0d151e9ad90750ec63ca21afc00b00f2393c159423ba9fa3ca203fc5f500fe124c08182b317da08ec00f8a8b1a36279c10886392582151c3ae835f16e632447a34547803e08ec31c860b1a3601fc07f800b050a361496084930d562e0c54589e71c02369c08183c100ee01e412d854716fe1d947504b7f8206007c3ba85af085651e22a3c01f151608445bf87750f2616bc2a391d717112dfe1d58087132e2dfc26a8d4f1be108ee03f8da7001618bc31a8f4b0f32124c00f8b730d5603fc0818bed0db2471c043823b06323d3c64e84e51bf237b46a18ddea38f002c03c807704221b6435582230f32007c8e38979054a0a744e788b0a38f049c80c8c4f2a56164a7a5d52300ff01fc8f982b280ff02c4005801f00fe25e46408a8a80ff084403f85b69b2f472c8de8439238d271622589c480ff47ec9f2801f00fe32045c4c5f51b2d01fe07d82111b4e002c1428e9923e637dc1e0801f190215dc4f38b891e9649e403f8ea90d8947ce8f991fb8eca4c9a8f9c00b23f603ec108822323e60ab474351fb9902007c3208a8b23e6008c4f38211255636e28f9c079134e25e40488ec6a33f44ac860840706f52e0e8cf801f0c820f046d3825b1705475e18c92f2a33f124c0818da7231334744444b89803e19041e0810304b6279c3e7857724f228bc5c1cecd106d2e06220843523ad2dfea2c83c1132e135403f89111e5243025bed215231213648cf4abd8ec24ac255dcabb157e2e245be84bd17012aee55d85670aa22dfc25e8b8295772aec56184bd157947861cc9072a3b3007c50b4d038c1a340a276c69f0d3a13b28ccc4e723311a5e09386969eaf15dc25e89e50b721d9c7ab51d38c6e265a5f9cbf300f9473e20190b6a39b329453884831935)) (q (ReplayFast.packedGroup 6 0x18cc31689d2865b2edc09b8db10f3a1a9c2488477200612fc012861506a20b8419680a717862f245e88559081a0f4c3a78ba1005e4d9c9b14351976e04dc6d8879d0d4e11dc2488615200600945148a8114e60f4c3a78a4d0cfa0d4453c467d976e04dc6d8879d0d4e11dc24886150cfa2a023a7c63307520e2480582a30935185680184bf06d218545148a7313e629e230ac56f06ee0b845e1921b179112fe5db81370c2a36c425f86a70f3a318428fc52501dd12fe09b861501de2edc6d88bb1004a11dc25f8c670f220e6436686a3201618cc316854b0bce400c36f82a318b630cc28f8c61092219f462c90b118bd12fe23b861501de2ec41d28bb70ef612fc63083690922400c62f8c590b361c442ab866f1a7242c44328c3307461d6c60087358dd23ddc53b44bf8b52185479f4369826e2edc801879d004a1cd41cb838106d229745d88ae11866297c4fa82bd0fb61f5c40c86151b620f4c45f86a720a618cc3168c5908ee275c25f8e9086d31cd41c08397065a2824526871302de0da436c899b14e91cd609b8bb70e6a0da452e8bb7026e1cd40779003004a07f43d08ae1014e2fbc3a78c328f43123409f93d88e9f36c43ce9269030a27bc6bc85db07a618cc4ea87008e6b18dc1488b2b05710da61968137176e400c3ce80ef03fe0d2c1ae8a090ade0da2196cbb70f3a0b8430a867d17a20e1c5d089ef065a2e4233ec3990649185609b85df176d0da61bb87871dc60da4418874f119a0f4c30d8706870f2edc80183730e2603bc10182e10696546c41a882f0fbe22f44fa8ac7041a1cd42a58569272e1e841918bc4865b04dc5db900301de36c4170832d0c2a2e82196c14b06960b841c38ac71dc60ddc2b78831106a0e0440c87df065a526c17b817108d62f221c3c2e1004a05e41c38c8f15421244191852317891856801834b04060b841b9951b106a148c3ef8bc513ea49ac563445b8cea12621d1c3a30ef61bac3ad4197818e05c420681970fae2184441845b0ea2235a245c4990d4911c62388493151237aa236cc970ace2b9a150c2230542488a204c0d31b09101606989a487ff143c28686150809036606c867d2452076423683fb0c1a18645598e7f148619f491481d9156639fc06c846d07f60ffc306861908fe1024145848a9487290c145923e9567036433e846d0c1a18641458ab28f0b2cbc3c2878718c12cbe66c878d18c92ace06c867d08da183430c891b0cfa11b41fd9024915722ac3c587811a1d22ae638877d18e9036633e846d07fe48a406c847f24624f9c45542dd94fa2f3416e8b668fd3530c29a85dd012e13443f4812693cf040c03449bb88be36fa48ec0472769209e4bd8e808fa7096c005419f887a02246a5819f0c8e10f4413855b1d851dde02a883e8ee717b4344844924660f223b2c07f010516ee019807489732fb43a28b72887f10f48f143d38f3a0f4a16ac2d50ade158c57b42d5a08a336a034d3e71c86017402f848e80cb08c40f18e7d00ca01a4247425783ce0cdc12b4297a6360b544f382588473534c907415582aa0cca0f6c67b047107a6a7694ef052d076e00583ca836b07a40ed81ed1dda38dc0f18d6d1d3606d464a41db83b607b4a5c823a83db07b403f80e303b6078c05084b901724c3404387d3123a35b411d831907520e9c0b486d3156635ca0f6c1db075a0e9c0f481ed111a3ac474d41ed83c608c498683ca83d3002c0edc1ed09e613e40ed87650b7207a43b9850f17b507b60f1823103da06cc14382fb8092050c5978ef083db1ddc0f68049087e3b54081807d00c6426418c812d0b76127417d84748b77078c1188773051217d431b85ba887f1ddc3b286a7087d16ee7418bf2887f4c345a88ed503b61d942dd8087087e3d6463789bb165f01fc597443f887e112c7b14b51a61a021c12d80a106f61f4a597c10101f624ac85088c48ff309bc3fc8d2a96574f9c58dc06111892b66069829495971394270906a9547100ca1e45378a6e07a46344a8b940e4674702902691d70d1c1a68c3a901b20344754a138d9a1b744d249f78c6e51624dfd0950a1511e6a1a8479069226fa4f4c34f29f1279e3168290912b48fc8bc870c90db1e8c30782be8f6b113c3da483f84e6358239dc2791e11173e071898d00a2358220ac9e70c8109762f885cf073906d6301839d0fde1ea43f6880f0be6097420a8dad03691c7e156922e8abb0a1400543ef8bda09ec6908d5687d714d46f5439b87ea1a1422a849c872b1c4c1ba8fea86730bb4679897084731c6c9c241c1965e484419c412d825a16244fb412d88ba1b4c4f481c101760e6c49880b3279e08e44da8587063620fc36e86cd134a439436f82b105220a2403094d3025a0fba11cc39b08ba41cc4f4873b0b0e128c4f481c1016602ec1cd86df279e1b4c1ca83eb0b0e08e400e89a111d21324480423993d2070405d80a107361b7c39d8abd08ba1b4c1ca83eb0b0e1e8c5f2871f112a2a8c4748a0b0bca21b4565855d04722caa4fbc6d317c127a62c386d323cd06e649881b8937711dc4aa8c9318dd0fae6e885f90dbe0faa3b6c2cd05611c7e2648ad888bb1b4c627845d0bea18e430580b3017618342c38a4e8b5716ac93e449b8e821cf46ae8b5087d702ec1f5445d803e161c22e849b073626ea22ec39b05721db422e858925ba19d42c380a100b2) (ReplayFast.packedGroup 6 0x15747d04007a0b6424c83181e921221a2c3018265210e415c1ce825d0fda1fbc84487fd101e1ea400384b120ba53348454265a1261a2c134805b08b60da415e88af116641743d388bb10220e8c22a86ab211107a6831905b0e623e8483b826520ae0e743f6880f0eb607a484985ef20c6415c020839d0fda1e9c3fa8843210e016c303801907ee0f7c9568b0d09fe35920f4c7311f42416c831907704ca415c1ce87ed101e1d6c2fa860d0f36418c82b87311f42125c84982b10572368c11e82ab0cae422421a825d0d0a07a2155c9310bce0aac391830e8eb7416c15d94111c62380484347318e62415a39cc3cb11191cc6831827300b2424c1bd8b331a9e2e5c22584350882423426a8ffb211e42243f4908a892f418c82b8731210a424c24b8fa117da002c845825b1229125e1588731210a415c84985ef01c63d04139908b24c6421ca66849721111cd62fb924105711cc6a4c82b88e2301fc086445b9e0e0da21f7c3ef210d0eb61398d4e874f249499c436b92621bd447e940504921b5c36490be855f0a6c91782d104861da4157931106d50d9614d836503c2203212fc6030ff108ee121890883c7368caae82b8836b116c2514087860e263202cc3ad074e006474d80871d6e01646d38eb0810f186ca5c81e30c3608c4144823a80b3016412f80871b5e06d212fc3ad074e006202cc0a100b106d6719825f06f5014e02980350bd6180c7084059836a016233ec60f14c1175e110898b0cee175c477466190f21c3230acca30a4232722e4d1d9143d151e0fc8bb48a3f01545ec44c1886a34c2164c66b05910ad61cc82b487570eac37f8b3a88e33f14895912d226e2a3c02a86011c5510fe21f930d200110fe2fc94b102ca3e5a205c40b086a10f42389037042e10fa238c40b086a11c425c80490086130225cc40b086a11c421791c9087e12e4081808700d112e6205843508e210bc8e48087087e147c25c909d09f204740a144b9881610d423884b88a3f102c21a8471087e06cc260d09d097305947f244719c5a10fa229c11d24c110fe2058439087a413421a949923a1102e20590432056114410b91e88817102c8f194992386112c8f491c3087e470c85184e5180d10fe7a48049036604740a184d517b9047608f811d1c2d102e23b840b085e38d42228e2d23d1102e20584492501102e21f9048875306d48df43a595b2233a0cfc5f1033d0e8e2f78ea286d317ac330435183fe151a194c44113890c1e00a84c085b306d44ce415d875e05720adc3d502b504a60be8306813304a404c42c187aa28ba150c1a9036a38820ccc22505b105261118b8a826f06143949552814b401c1bd9022803305740a48019014a04dc00f8bb114de51e415c80b917ce317c57081710142007c631819901a20a8462c847b1a72218c3ec86df11e6316a150c4710561066662f82b901722b840b881f5016202842cd801f18c619ac4c28c670efa2fbc3888c3307520a8462c8a410e6246fc1df8198854311ec4f9419998020e9463286eb11fe232c160881d20a5052609b8019042202940ae801f14de0ae405080b915c251e40fa832518ce2fbc61983a91d2611ac0c289ef054244ca00cc15d026e007ca128a6502ba006436f8c66803305740a48c330e5a04dc00f94250402318c3c480a525e20ae457080a10ace51e451185ad0cba226442f84530816066462f8711003106669a0937d09d616520a4c13702ba007ca128201014a4bc415c8ae101422fbca3c40a5872e0574052839918cd02960ae8ae12ab2057462b815d15c204dc00f815d18c619743be81f506de2ec433583a5130e0e0461983290e2605bc0cc936511be236445e81330142029444f881f0b92349ca128f2f18b2167c6a681491159057609b801f130a07fc1a894a928820d2c1d190ab09724bc41b494a111ca148c28e8835105e521ca3087df117a51e42b7851f1e5e0ae41c08615179a310c659816f182205746a6461585c60ca45d0451f8422007c0ff80a1016e02c40cd897b02e23a3c5e482e319a112e609b801f06a250b4a2043a3826e007c25c83a30dbe521a1d1c137003e0e8ca50856b28f112e636f8137003e29bc1d1835109721b7428f82fb189d147e00f84bf9f560a4225cc137003e0e8ca509487026a12e41cc908f0762420225cc137003e29bc1a884bf1d12051c62780a100b21b7439e801f0e8235d43a282b108e24f9425c8290897f4fdc1a8c6d306a10e8e05c8dd086a304dc00f8351284a1b64290948686d304dc00f910f21550d4609b801f130a29bc1a8807f0c5e0da41b782870462078c4ff8a3105610da609b801f06a201fca3c8a4114de18d43178799042242ac3c081ff130a1c242dc8e7f0a960a1c11881e3116228c415982b1014202e405b80b101fa0c644f6816d06d20ed485e833f070e197460a4369906a20bc3ef88bd03360da439c43878dea26d21b4c65d15f10d4609b801f14de0a4403b828905c31e643868af1223904de5db81370bbe0b82193c1cb064d0cb6674867311320a4c3ec88f105650b8625f80ef0a3e54c2077c4bf01de1e1c5db81371b620e7c3ce90030d4e11dc248832d05c228a45398a090b3e19bc2c38a8106d229e469c87110aae219485883a30eb6293439a8a3c85c30cb45db81371b621e7425f802505c22b1c2c38bd1070e0e5c5d0817907a6))) (q (q (ReplayFast.packedGroup 6 0x244156850508120c345188d870e16088c4ff8eb90c1e21b443c888d11fa0d8c394831b03ee4bdc0d99134861b024443d8855061a34246c34505a5962c341864409855a17d420480bb0a0a49dc0ee863b02722bac759450580b2102414f829b055a088c3858709092e0afc258897f17fe357416b872b03ce272c2468894896318244ff449780b2125a204c29f05360ab4048830d00b2102415f8497859e2782204c5f50526088c36489ff0c1e10245a3430d8bea49dc0ee88550c76012484c830d23f20f2a0fdc56703f633a49468cd281eb080c1768669018e03d44b844539eb62cda214cbdf12a90f0e1d4800a873b01642294109873a0f0c33b81090962321c00f83d3a7ce54aa1e1c60702124bc488a43a18026125a1c4c29b0561042621481090c8a303a084c4290a0a0f4c00f8607071222ac1ce83c30e460e8439881f502de04246018c27184a512c60e8713019216743748835105a074c454881f0d3504261e98109073a1bde12088d50ded1cc64558109073a2c1c5718b0b15aa2c2458181ff1d760d2ca8d859d0dd22bfca2e882c8e470f0c1e98109073a1c8c1208df70536312c28e8c488e4710a41e98109073a19945fc43c388520f4c084839d07861994084839d0df22fe21e1c76d0c0e1c8c214850507a6007c1c488ab02120e743988ae303fe0ed456a882d0482349440f83c31bed1cc63b686070e4610a428283d30e621d6a3b6c429071204241ce86f9184d1d6e214860702120e7437c8c028e6305bc084839d1dc620d441687df103e1d2c9cc829326324ce46fb876f0ec219fc1208c251836149461089e5183e248c925472382120e7437c8f288ccb0e0415744298c0e315c1ce8665053e04241e9850508522e6437587231a791bae00f868115ca46dc357c07f051119961e98505073a4ce433d867f0e6210a2282c3d30c0e04241ce836f055e40ba214c33f03fe0f4c00f8607071222ac1ce83b5105a207c21494111bee34f4149829b0cce14143758ca90cca2b749e88afe8ccb4e6461f4505961234449cc8c4a88530cfc1e9801f0c0e0e2445581ff076a20c440c88350fbe08c43d995171612344417b839d01a604242148c4b02de1d2c3ad8cf687130f4c3038109073a0e24817850512161abc14982310da6199457187b31611199618e8f29003e07d40a58c570f661994625816f065d199694c876c865f20c44168819103e208419745058c0e0e7408483d3071240bc1cc86af0572090405086d31e522fe456a8c03184a05bc0fc951b106a1f7c0ca81350dbe306a1e9c607222a1efc3bd8109073a1e84248879b048227741ce81090cca079c5cc83d30c6614123cdc60718ae181c3bd8f290fae1efc3d084910f3640bc5f8839f2a3620d45388c0f187e2bb464d814b02de167c06381d28faf1dec65347bf873a19dc353879d0f431dec8fa479b900a0e723bdc1091dea0e721c4c389055d1916084839d04821bd446a938d0dee1912303d4630c0d1dce36689ac855f034c5cc82ae8edb308c3d98d0c8eb71b3c37084048e9f4ce433d867f0e632e644ff4723848a27fa37bc0d317324ff41208e99053a34f44bc91b68c8b4454303c109073a0e3490f954b27aa0e2c90b91eb26e2385c6a9460384824ff414e8494896304241ce84b10c060e5c18d82910d7617d43b689a48c070a1c08444b182120a1c245caeb2a550f4e1e9848a892f008c884445b9352277a15ec38b1e45042615e81090e06190400589c116b510a61c0880c857b413c15e43c98bee4bb215ec01f057a0f24084852516dd0fbe2b387be8793007c1e082bd16b504265ad83ef14e2042458783c887ef1bcc07343c996e20fdc1e4801f150e0b9c8278c7287ef2dc41fb839d150e0bac1738d0d18e60f043cf93d50416342c214847724bd10a65848c4b274e34421fbc01f1a1a0ba4a318c7287df2d6c00f8ca505d2518c62b43c99a1a2dc417482eb18e64aa4543439d80320e743cf83bd071600621cec019073a2c3c1e08c2e873b0e7400c8b0f07822f521cec01907160e6c1728019255a2c34541439ba8c600621b5c38105450ca61c082a306231b3c2f341eb803e1e440f586cd073241cc62787671f7a368c3a7845d1c2e3e3caae831b050e0cc418841eb80b21e440f586a28617005418586f6861f0e041b5411980b218cc42d80130f3a4b7400f80250c5a3cac60684f50b724cc40ea81d90d3a12447038d5d0bce19144d2801925ba13d479584d50c6649041f3868504b604646cc842885bb112c736426984b609a215ec10914e109a616e82eb1765099619491e5086647ba12ec5dd1d7231e20f4c675287a2162003c1e92122001c39a908483d3415c0039085092e424c30d825d1f422ea40f4908f04d2422c15e8ffb1a96067c3f690890f4e1fec132839b210d0af60039499210909a682b825d1f42355c30d825d1752424c7d0905703d2423c22286890fde1ea46be85c3121907a630d825d1752415c84981e9211609a47fd87732772352a0f4d09303d2186c12e8ba920ae424c13290890c8e09a47fd843d079109a60038e2d2109099612e8fa120ae001c84287fb07dd09760038e79210907a63459062800f07a48489093000e422c82b906304ea2452003d05720c607a484880070e623e84849868b04ea376c3ff90870fe218644dd88bb074642220f4c0070e62) (ReplayFast.packedGroup 6 0x104e7ba870c87f717d434f830d081218fa0ddc57b02f608340dd4271826a2bb2056c59f0b3615dc57a8caf1942124c0538a78802f02b400b81939c06059c768401784e202b42cf859b0b3a16642fc80170326152c209843b199e32c466389ab185a05ec4ec83c703760fec7fa443b802e1c5410681bb02f617e42cd859d198a0f8c7958ef724d5104e00b854b0e2a166c2ce87fb082608340dd817b198a3cac28644138ff6005c2a587150bf2166c2ce859907c6333c24f8cc6832702b410b8192846b1f5c233887a832738742fc94b10a81005e04285f92962085c1f1885b1e56135400b84130fc2356470e8e190326001c11a83151be908d62cf859b023608d445c88771c12215c3fd8e0f08764da23f0c18f0a8305946c74413842e17e42cf859b0b3a16645778af715e62bd447f83fb0ff61502138c0ad010a166c2cc895f12c609c410b8951031e2bdc2098af484e3085c62a40ad84e20214098930d102613e43f080ad1c811f863a9859f0b3607340e4874d0b3232bc6588cab0af616bc2bc8c9b15de32dc05387e114e60dbc1bb92a318b102b6056930d08be3c1479080390be2235c9c48de510b9204e9868e9f010a3c54790864b88a20422276c1691da102b605684e7a61a3bfa138d30d12bd02b698680ad097621443fb82711e4112ee47884b71cea15746bb4271a61a3b4472085f104e23a7a056d30d1e364ddc42887f71e363a7c0568e40822b4ddc25b8d94810b02146cf8115261a36f208acda5010a367c08a8dcd09da166c2f9804107be20ec4398235062e36ca08ac4ed1b4a04546e984e7108e20ec1614115810a367c27984ed097604546e044ed89c2374c26c8dcd097637040428d9f09ce21743fb89331b6e369432587ff1bae096c2fa860d09da18f225dc0851b3e204c4258857121a138426c8dd309763732486c8130f4e20ec4864813810a367c47884b726ee36a46aa8d131bad139e0428d9f09771ae417c8dc704c637721f0c6b3023612ea042c4e71b7a021426a8933030607443a688131ba624ac41d8873269a37346ee83e108961cbc08488f311c207942498c571b1629c2495c4e71b7a021426a890c9027139c6de803f010a13542758dcd269a1eb442088131bb9248e2f583de922b17ac9f1934c89cf17e4a58891487c3166c2cc84e7007e17bc22583e0822b24cc2cf8922810b02146e989330b3e138c7448dbd022a375c29e8dc112473274655843308be371a08ace891b7a00fc0428dd309c6060c3ac859f039207443a68599122a01fc08a8cbd193a32ac53a896d03ca112c65f8c5b05da4a3a48ac1651aa9045649981151b8e214c6ee4085810a085c6de408589ca085c6de803f010a377229ec8d51aa102164298dc71266167c2cd8599195632ec65e85350a7a16c49eb808517f524361618da48543017c02e82a08c9b024c048864c921735647148e0f096e10d400148e3806a00fc6ac485384c6214c47149098b36328247fd4550ebe3d5a473c59f0b32239c25e8d1491e7166c2ce859919fa12f468248f18b3e167478848d7887a113c782488f8112167c2cd843b111e235a466c8d5119923862cf859b0b3a339467384bd19c5193674a864d1e09237e084896091af166c2cc843b26bd09c61388d6291ab49649bb48cf807623362f78b94896f167c2ce932084c710d49c4405b8c02167c2ce826300b608ac25b83f891970d1c63341b9872e06e2464c01f068e2e9a052d011014a3c7438788c92046401c6a78b3309ca40a46448ff891933f743da80e9119617cc5cb926323211ed686c844f21cd029605288c901d2233486c90db21ce01543da48cd86f6232e8c691810be21dda464cfd306f63eba45fc8e113722632458c40b23e122b63b48bfd2831229e1018fb0912b229c15948798f3a1a8a432c5952269218e4ed92b890bf36c435346698cd2252a19dc0d3048234f470f876f067521662158108905f034c69e86eb05a10cee03b8079067520863be947c903b187c4a548118e361cfc9e647e9990e01f202cc0590fd1203e02c89e68cc30164330411d80b20472406c0591e991fe602c928a852f016414b406980b201a22dbc0590b6d068e02c81a28fb701644e3449b80b2126a3ebc059137d07be02c81ee89db0164276469780b21a5a3e0c05912551afe02c86be8f7f0164899409580b202520b0c05902c11e8602c8ffc891f0164247479b80b22c7a0c3c059030d1dee02c8bfe8ef30164518412580b204923bac0591db11db602c88c88c9f0164327475b80b230da398c05925e51cae02c92be8e530164634472380b240fa374c05916f11af602c91b88d6f016487f46b580b21f0234dc0591ca105de02c81768b4301642d0464580b2278222cc05908b118ee02c8a1a8c0f016435e457180b23572282c0591a69053e02c814e8813016443c436380b22a32093c059024d0c3602c897e855701643bc422380b21dd20f8c05903e1085607384bd0ae107de02c81a1027a06a42d04143852217d48fb805903ee088c0a18a310c5e27fa0a1c0590bea024493b887b10aa1adc35a8b89003e0f2c82782ad03ba01245758143055625bc1668215125507de2fa91f700b20ab404882230a0a10241868a310e16361c0fb89ff0c1e21b443c88fd06c61ca418d8b7725ee181c55c859316f9181e8bb90d7166645f20fbc0590172)) (q (ReplayFast.packedGroup 6 0x203c7b3400180ae01fc07680170d72026c4af8001123e0d84056944509d623cc2258950815b005c03f836108ba024c012804307da21543848f1328d651b204dc05700fe005c04d8e4300fe02b477884a8815b01fc6f1807f004a005c02185f507da51ac769845d0de621ea04dc0570aba01fc00284d509d6026c2f780ad0896063c742803f0f2a23c2056c61b0005026e27584d5004a005c02180ed0b36166473a8f1511e22134425889310ae1934aae8189064615cc2ba84390e5e3c1477c84630eea06b40d2812712d225f439140578c3603b400280ad00ae06347878d7709e6026a0c6c0ad0bde06342258002831b1354002818d11c60f7c41d87a7096e36242758d8e831f063470c84eb1c39063627c84f31ecd02b6076800512be245c4ac85ef00021ae425b891f0f4e20ec46e80310896258c17c895080af186c002800300ae10d422585ef015a06340b48ee4831b00140568035096e1e9c41d83df006202140b48536815b005c6c48d8f00b23602042c01700b21f94485405781da001400b8f0f1aee015425b885110961eec42b864d00ae021404b809b82ca380a04bc12313064dc2042c5f501c6007c592825b0b76390202bc0ed1aee03b473a84b710a21fdc72085f1175d000e00b80a103061d642cf81c903a21d342cc8ca3193604242488493194a29c43e686988003167c2ce85ef086a098c001884707e620ec0004005800a015c26a84db010a02b41f0809680af001400b809b10ea200447880ad01da257c7018e7502ca35dc021810300ad03b62fc9241002d02b643a8801000a4c349bb84bb1e35026e002859f0b3616749a683e1096a12cc00485c507f2213444080170b3a1664293809b015a380c9878e230e0a37ea056c4fb062e3afa04dc085012f0c5c9868ebe810b005c9c58e02800b167c2cd859d09b2021425a84b3000a03b2042c59f0b3a21d43d6880110820fc41f985bf0b15005e04b809b031e021400b803b0b3e166c2ce84d9015a12d425980ed801217043ca83f2815b005c04d818f012e1364042803b0b3e167443a87ad1002210473983f0812f026c0c7875d01da06340f785b1012e073400b8e1909ca14f40568f6c81371d74076818d03de16c42d7845f0136108c2d0418f8eba03b40c681ef0b62025c0e68085002e00ec704818f1e5a139448a8f36812f14d404b8696831f005c0e68e0909ca02b62fa81ef0eba06342d780850b36063c65d926b0159063e0f7818d01da16742bb85790a6a268c11a8cb8831b063c0428017039a063470e844d1211063e0e6818d031e005c042840f1c4638a41e2883b0f4e06ec70484b711e235642ae8de6837707340c68085002e387422680ed0eba117c0dd440f810a005c0e6818d1c3a11340c780ed03de1d742cf859d08c2327470482b708be32b20c6c085002e103c22781ef0eba06ec2488493031906ee0c781cd002e0f542cf8ce311c213f20c6c085002e103c22781ef031e03b43ae849d08be06342338c9c831b021400b840f089e07bc0f28c57021207342ce88c719fe06ec0c68b0288cf166c15b8ca0881f063c00b859b0b321f847be840f0ae6224c420883888c3005c2f58085007623541ee418f839a10dc00b40ed839a005c076818f086f13942708e1c831f0214076853b031e4da4423883b039a005c72a850d1bc1063e076853b039a005c042859b0b323d147078461031e15cc44988411caa392a076c1ef08ce15e42bb854b039a005c0428541086e4da40848847107603b434984e51bdd1a4e0428017086e04240f7875d00761d643a9859f10a6338c67c8693092233d22a0c1ef08ce15e42bb875d002e02142cf84611ea2113c671849117f5119e00b80850a82119c0f7875d010a166c67885850159150604280170b36118421b8ca088c3073400b84e51c1d07be2cd8599199e1664651875d093202140f78017089e16742cc854108c2331a2a0c085002e10dc0e68e0f026a35fc72544618b3226ac23081cd0eba005c1ea85350836117c79e8e290d8e1f5c29e85f51f0507be0f7859915ed10ee005886c831b02140c18759031e06347988541141d103e0e680851c52063c7be41ef839a31542cc94f50afe328c0e6801707aa02142cc8437089e3d447148535081e32f20e6c1ef039a02142338016839b10ec0f7859b039a13e429d8ca10b3a0adc64f453b802e021421b844d1e8907360f78017010a0734233c437089e3d420e6c7530b36073464e8ca108ce15ec2bc8aed19520f043b344678b3632840f780172682119c18c83c10a751d9e4cd8c5688cf24fca0c41ef8b3607bc3f08ca108ce1d9c18c8cee8ecf07bc3f08467062e005c18c92ad08d614ee8178a931c7914de2708eea88cf07bc230c7e10877166465142b79eae1d7c21d41ef8eba13e464482b708c2117c2338537010a005c227875d0b5e327426c89091e5a14ec2bc854103de3db229bcc89002e39945d18f7288cf16742cc8cc70eba0adc22f8c8909f20c5c00b808516f6119c3af8767063224c429b844f120114de3ae8461002e166c2cc8f730ff617d426c8537083634ba15bc6ab06320ada35ac09b084616c42d785a18b421ad23fdc085002e00ec7b98ecb1f060f8426c92d112451f8600b8085089e11347be475d810a005c494844f11bd1506042801700762332286ce59111e392a21dc75d0429) (q (ReplayFast.packedGroup 6 0x7c73e408f8342012431982850c5a007c012812303be078408f808f0ff24684016849f1da60dac0c341238092007c012869b02460234048863b02b20a5a091c69b12f6048401681f1249a048c28280df07fd06860248633003e00940d881a903421a6c0d68983016625a415881231d7a440c14f8238835b06cc81c89f6834b18b42fa89f9088e10ac6d8869f032715c45ab418f8e1e0636084835e83130cc414341838bea102431e4177970e095208ec0c5114d046e00f802513150456144829100c2444207cc9570a3614946454001800222a2072c00101c903b600081d2815b1d0c39f822281372874143406f8d9a1b741e3406b80d647f4862406b808200f4832406780ce459489f916a80cf019c8a484452295019e2208a4a80b70b340bb4057920e34a2028c10f01aa31aa00bcb1719b62bdc2b68cbc801b05ec9a885490afe12a2004c5f5000b15c42f34003a22e3b3a000c003000a00040b38d6e80030024000893480130034001800909ca000402b89528003005c6148000801b005c021807f276a0006000800302ce3b5a004c001002e0024a4c8efe801303b40028d7712be30a400b400582ca000e00b8003000a526470140058006005c00280b3002e0244049804927ea003427d831706323c3c7828e951d7e0a6477c400580124c3400b8049001a3c3c18b8ebf000a3b42006c4f32a3100164af8005002e012408d86b307c221f440a82fd063e04748d08e748013001400b81b1126207da002c00109cd000e000801700061ae4002804909e6133c0068051001218ec02d85071df606c4a8c4009802e13cc35c84cf0012009402480510fca54642dc81f70ebe51aa02dc01709e61ae426780010b3e024c04883170c76141c3f28ec51e623a5c79284332a1d01461069518801b005c279804900a200340d4951880a3005c27986b9099e0024012812316ee0124000808d13d600b4473806709c21f94798400d802e13cc35c84cf00120124006808f034202f2006c01709e61ae42678009004a01240f88dbb12f5002609180492a323dc40d081a92566269c0ab81f0800b000c000801712c63824002810501fa049c004800d09aa10dc2548efd0a72141c35b400d8b3616742cc8cc7240e333a004c01701fa0414081859f0b3616745208cad195e267c05b80b1097a0d8c6558539086d001600480011c123f3c00b40038002005c0018e09000a3f3c00180099ab205a46fd40058006386426c80011c12258c00b859d0b32007c08188e31bde01442938703000a388c74e8de0800b17d4006400380021d5c3a6859d0b32001402d85f300de05a404d85f500060b0c41d8841108e21cc44085270e0e234403587031182038c00f894900123cb4006c60d0c71002600081830eb2167c2cd874d0b3a12d4259800d0012171c41f84191d4a3aac34c845f196501ae037800302d22524012809b0bea01bc0b4805b002e0124000859b0b3a1664161883b1082211c43988810a4e1c0c0568f2d0c1a01ac31c8d031c1a40642488cce815b000400b859f0b36167425a84b3001a171c20c8ed71dba18340358d02813701bc0b480051ddd01be002805b015a01bc04d40ad815a005c03f810312a502b600f8017009200046ca89591af617d408280fd0c1a0aac31e82871c92280442291a0813701040008017013636544ac8d7b0c1a01ac6818d8110a6366a035c01b00d5026e000941f00c6026c489406b804a4dc4035801d009206840d4879a8137005c924955d012f0a84a0f408580fe4702037c01709b2138448b8d891eda3d9c03f92491f1d016e49a805b1abe05a471c40518b36167443f888110e621046b484b2800b0014028893500b7000400b810323823912028c005002e012402887d3166501460008f2d122e018c02840579d3a2582028d247002d00160028d8909b2357c161883b10e60f8418b8d6a800b000c0b48e2f1c71000e00b84d509b2138448b8f6703660e72000c59d000a00040018051022a1e9c41d80571b123db4405862904f6394a02bc05100ae25640b4894880af015c0288003000201bc02b805b012e014400188e3000204543d3883b07be1394042405b80a2000c4718001022a1e9c41d805b0bd610dc1ef405b80a2000402d409780a2000c4718001022a1e9c41d84d507be01be2f5805b9c4605946ca405781da014435c8017009213cc2678f712a32068402d897b0d6e015a02dcdbb002d015e0918049012e00b41e5806e80a3000400280170b3e1674021805700b63db44a98e230206048c012809b07e60144924802c8137000400b805b00ae397c71180051eda000c3d3883b05861f942708f7880b7000c9bb87a7115e1804002809b1ca6016c772409b80064ddc3d388af109a22043008057013602b46fd8705259209fc6f740ad802e16742cc8e390fca1c1472c84e10a4d026e001937710a21fdc2f5823680b71c1413c92c880af000c272853d0002059c777400381da000c2768d76800703b44af80011e364ddc4258857002e19340028f0f02060094aae80031c060a8407c400381da001478780011e364ddc00b884b10ae19340018e751c8217b401e805a8007257c00b8103012e064a000c00101da3c8402b8d9b0aba3a3400188f080af03b40008f21096e000e42887f70fd63992000c61b01da001400b805700023c3c48b80030896) (ReplayFast.packedGroup 6 0x182403f801f0311064e00f898d03132eb4a2d8682823f193c20f87990931047673e805f023d003e2ef811d0f2e007c012800f248618c4987869d03123ae412e81db0326193c329846316ae1bd491792a4832711d485b871c8313007c012924309321a7498786310da6003c36c87970ef60fec4eb8193016602ec99287db03b60624169419389321a74987801f1cfa164c46185970796076491793568313092c5aa41638dea4a920a0cacb09c6419209dc1091cb904760078141003e0474a4684912a7d04763cb801f036a129c361930f027604720a0c14108ca4e2c0b18031118604720b1c79702821194351414180c601b49c583ca8277010c6e7412f8dde270a08ec631006204661e58645216503bea2c94fd1e72541a070c5d91235023602e847480fb2f2c08e8a7a806300c408480310c6e28e431b803123ea135412d81c302323b341af403181c201f431986370c5a007c012945900621dbc4c5867524a100c631b807d28b2038404680310c6618b400f802501de369c913828700220acc097869f0ae2179c14f86551f4a0962097c2b328b23da46c684311bd613d410a40ef811a00c4319862d1392222434f85710a5d038603e81ba811b01f431b93f70c664904046812d0c6e01f4a2c80ef0c5a007c01280b3017625a46f985e7025e0ca41cb813f23620c6c09f8e7101c213f2097c63700fa5164319924100621d7c34f8a4f01ce019c0b18a2e811b413c31b807d1e7e18b43199241003e00941948b2d03ea135407780a10062096c3c2915d025e20d4046831104b627741208ea9181504be00f8025076e07ac51a408d965a1f7c3e5812f141a0234622412f8aca111453d8d3717950236292896a80fb04bc00f803100fa01a40468a90825f00c45a791891b2201f63ce80310c66096c00f932500fa27e46d383e7011e1bb42288ff7013705947c6408f9fa20594837407da482390c03e914f21a6351c8b5407d909201f422590cf22b2353c4828aca80fb451c48290f48063069431b8db10c6600c454a90f70c6e00c442f879d1b622a547b4807d011a0694319862d003e023c04d8595036e077204dc0250d9e179c5ab88950b22106c9259458811f217c3ce8db111b62a546c6801f004a367436785e703620a3a018c6371b62007c012869f0ae207ac018408d8c66490400f808d012e0f2a018c1a500fa026c018869f0c66490431b8db10c5a007c01285e7011e038601281a7035e06cc44a80bb0166195414f822300d2497414387bf091e03840c4812e81371a7c31986371b6218b400f80250c0e179c09d81a7036e06bc0d988950caa0a7c111806901361efa09dc6371b621a7c018813b003e009431686330c0e179c920808f828219644eb8591169e01a404782868283007c73e8091055a195414f85151f1e088c143809b04b104ee00f802503d500c634f8633248218dc6d8801f101e024c143806500622d3c231813b0a6a22941f58607112a0a5c70b8d230756134a09dc2870126347c111801f121e18cc920862d0276064c158413b969e007c0328025036e0ab414b8e8b0b2223e42c6407d838e0ae415981a50c6e36c4319862d003e0094627952b070216540e481cd10be12640e8808d028204ec1e58a85238a01f20e8c57116ae06b478e41cd8c5a18cc0d285950d3e2fa43678b568393313c0e381a52a5613d42ca41c7834a364415c8b4f05661aac78e8319035b059c5ac41a5834a4b74319930f0c5a1b3c00f80250bce47ac0d882b2834b007c0d6808d0796069404bc0971c8506ee31b93f6835b06b40dd8b4f00624cc20ddc637209e06b40dd801926324ff424c8ea9099106ee0d282850c6618b400f8025055a285452281430d9e179c0d8c29f003106b60d286330c6e18b400f83cb035a0244aae82ad025a40e477881dd063608f427e94fd095906b60d283cb003e06a615883971c85069631b81a5056503be31b87610d3a19d407741a18896110487c419f806628ea0b1c0930b221094234848e824702ec027411f80ba1dd2077c85f0d4e500451740a584ca365a018c285011a096c0478dc9014a03bc0b4803102ca41e2018c0330be208ac3fa884306f600c4225908081df03bc8388d4f231903be0778163213d03be6a78f0909c242ba052c0a51f523c247f340a5814a3f647e991991f3d0296052837b1e123e9a052c1671f45023e31b84990782007c047824101dd023e31b808f09320f0400f806502121a7c6d8808d050a18b412d8259108a0294754811f21ce420c784918c823f047c83c81651fa5047e21a89d11a9e139483d40a5803e019493a86370c660a14316927d25261aac3b685dd0a6a0a5c0e38700811f18dc142825b011e126493a83c11d520292047c637003e090424c83c101dd023608f8c3d011a18dc142825b011e029493a8b4f27ed023e31b811f0246023c754412383864fda047c08d0572047c04791d2823f047c046825b0276050415982b923d60e0485a801929f240448609139202a44bc27b819f2269047e04686370c660acc0a0813b057247ac1c090b5003253e41f388891d99023e189924c811b007c0d08e7d0342007c9b881a1050a0234048829727ea023c72b8091011a4c6c31b828504b6135498794fd07820064605816914d5023e0d08285011e076408f812301220a5c240924c8247007c9b8411f8342))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc040825b03a645348b18ff322b5074e081807f0086042418f81d2862f040c03f80810086544418b832383a60c7c084894f19350c7e25c91ed085a475218bc1032a2201fc00f804307ca074c4aa87cf1dce13a422b81090972468a17dc3131a9d020672194990016020418b82fb063e002c12d8ff3229d0c7ea4c8103063d0bee081825b0b66461426a82fb06250c5e8cb80818206007ca4c808123261a243628ca48103040c00f9499062e020418fc6c502110c5e2178a328627139402c40ab818a080c3c58fb7015620b430d88030fce0a32188c34b16450c160538a4c847308e41e542fd98660cfc5fb42d785ae0aca0c4cfc703122d1216ec0491fc10b5e355885885a7195c0d842cd911a0a44143860f04b10b0e018808280730b0c020803920650b0e80690ec8583529c635403793fa402401b9058856f18046d042af8c1e022424b80188557034c1b782af142628d2150c44702110a6637a83812a6a0c0447e940526da19f495c412b82561dc214bc7810f7a249a14ad15316b50a3e23b801f052a0354533421987164ab466d41618d56195c0b0408d82120212044c5f501f1018e031808c810b021473c8081810a020452b914921961f4c6a74085810241a40b28fca81034c340449149219602140408d4e8113432c10c914909c213648b0808922bd086626a94c4810b0a5c8af808509b2135c14c9148810b432c898829722be0c5c893828f229208648a88921010a3f2a147c28f05334c4c8b0428fa19653448a49131051e24847e5428f80fe53448a4829722be432c2a5828f09b90a5e14b916109e617d415084e105310a862fa84f32196459414b916105ba0a66a4f9148852f432c9869149011332248ab91650c8e0b045bb8529163220ec423841701121f9480d428f812e2f5a132c08104ca41a213cc60d01f1099686591490cda458a131cab71bd1097648d8a468433086496882c284af0cfc51e425594fe33741768c6484a7303c60a8485182508f64bc80fb024908e60269356846f17d430780f88227044c86c90e121aa2a7c1ee4113a4a62a4c3f691710226461a11ad0c1225637f46a7422ba5060eec3b0871e842b01044c9403f807e00f471341f5a27a44ec21a9142839b031c0e641ef8aee0ada0f5c5d50b9a03e20f0c40901f106ee0f0869d0bee216c009930f03760134974873483c317dc1f186d90bee52c47ed41dda9a6125c76741db98b211f452e41d3a2c622c408441af95d6272c16b415182a2412c2ad8559195105466508b1319a904aea6e812382a2385207cc63f006218e2075c12b0245012e0259532815b395c143404d806202b43cf879d0d3e1d7c0e48677003e074c3e1943d01f206bc159804d0016007c35581db01d62a2c53841db8016007c23c8ab6835f06bc00d8eb4835f002c012946b153203ac47487e3134103e6056869f006207240e987c3287a1e7c3ce875f0cee007c0128845009651ac52a8a9913f603e4a7882e708fa02f40d7913083a700c400583cb039202b43af879d0c1e076c4c4803100160f2c0e480ad0ebe1e7430781db03a64fda0edc9cd28b1074e018800b079649d4018800b0796487405682cd0d3e531c6f593fb154502b601887650bea02b401881c9082902b601881c90cee17dc98783c90e6a48ac63c863f05660b5ca08860b08120a6c0f086ab015a1e8410b84ef223507460188764839b05bc076882506b50726442862b0062072437a877b263649c479a82568393221431580310cee1dec16941c3808e1d8a02cc1cd00b2085c83c4059a10607247cf81c300b241841d69054839307447fc81c920fa203c0e641d1889e070a0e6d061039a3fe4840864b21050736840949920f2420c22581c2839307347fc81c920f2420c0e184451c5a42020e6d0612106112408441c9a0c2420c2208108838f0e8478c41c38212418202cc4d51d1241e42278435089611047fc907b210241f402c892c837700c41fd41b7814e04220dac65d021106ce384864f001106c65f4810880b70e5ca958da3017626d2006c00d000a0a44002801f001a524402d85a307a5016e02d820b1d5106be0c9800c82570d2c1a241238a0630ea02dc00524310036002801f004a490c1058b9a800b00c40028397035e06cc00581b10796007c012812d024628ac1df831b0bea1b8c1818da3056254ac7f691a1005a4ecca7c8065114200340954005837606cc018800b03620f2c307812d000a070c0db824b036a0a74091805a836b1e5c69481b51b1906de37a8031036e19f20e1c0050c6200c400581b10796007c012898b060a175a0ddc6310062002c0d883cb003e009409681d7000a21c433181b78dea18c43cb860f003e009469489d71b1a1afc0dac00f1a89001631887970062002c0d883cb0c1e007c012825311de29a414f8004836700c400581b109160f2a0d8c3970e6906be1c688e8834f25dc59f41a58e7a1d041114155848e05520c9c0310d49037e06f936a83130cfc59c41478d62051a0c1c015030619e424c418380fe007c3b48761030653dc9d484b0802b007ca7b86d90926084400f87610b721da40c1818901fa005405b801d03261bac11d419380fe1d8424982110b72062407e85b7289a00645484015803e01fc3b4876103064ea4a7b86090bea062405c876f03260054011875b024e406436985928313) (ReplayFast.packedGroup 6 0x1dc03c8103020e051c9fb849305ae164c4cb817f246a1cac0a981aa820f4fdc08184930d56222451c40ff8206313a04ac1030566025473c800b00f2040c07f810700fe1b6407192f1062e0ae41c087f929f2222464e8aed026a3fdc8369067045e414204ac6d31cf21b64005807f00ee040c07f831725e20ae41c08289056653e442c82e10b2900de08182b925e201fc46281031cf20c6401b800b062a1b3c36c86e100ee03fc0c784eb04920f042499275012a0acc4d286ab04b20c7408981ad1d99044e5168f1d0225025603f88c50016398c37085d5048a1f5c04a4249831e13ac03f88c50016398c36786d90dc209242ea86190fae5162124c07f118a002c73180770bce09242028258849301fc462800b1ec228042c882a70931063e03f88c50016398c18c83150d9e1b8473c807700f203fc083818f249a09242f384fd07f61cc20c7c6d909aa39e4005825b0206106c1e08493031e3ca416b89f8883701fc0058e6306321b6426a8e7904b6040c0c7841b0856518c794441b8932002c03b807908361074a15802c8837040c6f582b2812b17540058103020e01fc15c838105662314124809488332c345f1431f863e313220bcaf914120bb4570441580960ae2208c5f51fb5103e3da900687e3249430842639f0e098c22490bc87c30f841864359818a0d6445383f1105910260b2805887f742e4261842086630cc451a403f807e41621f5c8f725250db60fe836c823317d430680f90c7a1a7408c42d385a60aca11cc01f1cfa08e21eec6f525a5015e34e801f004a1e44018805703921d9496981bb079508162528530817f081405f43218efe158c190436d818a0db2194d43d00310c2e122941084f32d4c1948b3083e32cf400f8be4835317dc13c4137852604da0a0c0090e16022208ec29b273e4c6424c86a8815b2b2c0a0914a812300c402e405f8d4202b202ec091035201fc0348e43291653dc2ae804300fe01a49f38e4307ba017c02e811d041a522c68382b103d6361a031c043004a3bc49f38e4313d6017c031820d241a07c20d4c07f1b4e06a4185807f1bc60acc2ae941105723dbc6dc830d03d50c2e03f855d1b4e06a4a0882b31bc619446dc41a9856612740d481c787ce04220d4c49d07d60212048c5f50aba0fec03f81a907f60c2c204807f1b4e0244156955d038e07ac04b80f92582183403485ab0149071e005807f07f60244aae830b08120ab46d3862f081e02940e38657241a0caa207c07f00d10fee1fd830b1b4e1d941428be9056641d404e8657282236e2204c07f18dd0fee03f8c6f02120c2c04243f98f2e40721f9c0bb01662d5217dc16f05f506460fc855103210c9e1938d00815720d405587cb28150fc640188a3058d0fb6291879d24d6330a125c0110036092c24a43eba0ea4732040c0fb02022634093808087cf41d415940a5810a029408441e98062332c0f443e18e421c9443143dd9a7a1fa2146c5771482109212ec28d04b90f6689c912b226a112c23843c9803e39ea1e3cf911f323e521e2c38311fa4b64124872708210efe38988ec875b15bc4f843ab814e04921d4cfbf202646bc21691a886930d2430f894307721d5446943a1874204b41d4856916d50ea65af86d9148e2dac1d0855716c652345b481ef0a3a2d821d0cab5074215bc5b543a1956a15ac5af8ab50ab20e84368831e8743159455a431f96ca0c7c81243279dc24d220c0c77f064e50ba0aac38106020efc3db8155009206042f189a0870b15bc771837727bd0dae554828104ea3ee21b3c1c900310d8e3828b6886c331bc04241a383464262179c38105e50b0623b82c086a31c9c7b5430b80fe128a028c47700a107a601881e881eb11ec07a426f8f0629b2029c26f00a508ee008823a833f1bc4330419788fa065a0adc03123c100de0ad8036823b140408e40418082067a011c02306150c1e3c58350805300a4183435f803e43ba1a2c1092059088e321822286772aec3564337886a0f620cbc559032d0cc62fa849a86530b8c5604323a0fe2a9a061c5632a2503063f680c301821e9218fc1ef16c50c5e36486d713490bee680837727ba1d2a179c179060248f211fc6f30af908ae366940d070a1bf41b3422989460212112ce79261a042454841d388ee10a4a538c6e829f117c35a8498824b19744104027804e298a040c00b00fe398c092808101620ea2092c07f1cc6040403b80fb024a2632040c0b10d82053c005807f1cc6010c1448003010225f419b876f0ebe513408181d302064c9c16040818206002c040808700fe0a240019511029e010c03b825b04b2172c2fd885b145a518c11487ef0f523aa438186250645074e00c8084829f002c040807f1cc6040407d833b04561b043a78ea8810f010c049836100fe03ec03b81030202021c7318289005a0ea41128deb0d56074c0a78153154508960018225124a48ba112c2250baa17744f691ad047d08960168427221a529c7858612810f0404112823c810302041b080870015074e1568eae810f0404081807701f601fc049825b0086398c016823d0752049c043949903a508d617a82f3057605720e9c059146e356c3f787a90fda21cc49682fb0b66462c8b891870d1e52cc28e8626810f096ca4c82348103390c005804300ee040c18b89191baa02041f292410ba6021a040c1030016)) (q (ReplayFast.packedGroup 6 0x77c0eb81e7062e1af200ec0370522060c14393a90c5e18d40528009020e007403681190d6e0d7c08f83810546061493c411f83061ba44eb830c82330ae41c08037050e041c036824305220acc0c18009003e53e43d74107813e00dc14882870c5e09640698316813f00dc14393a9052218d40298009003e1bd4123812310e2205c181898d1bb2013c152811f013d03e600f800919ad038600483c8819b007c2928d488153030c57640a5806e06e204fcedf013d013e5aa80a5009d027619f8b9c802b0e8410d801516e9022e00483cf163a00245d284771602007c5028f33011615bc1bb832319ad024e5e980168117002423b801f0cba0fbc66b4053806e06ec148800924721e8c523400980a600241e08493006e11dc00f8019013a2f0464d8c57194a03340ff80e116b6024c52983070c3e186c30e8d31106220d44168d3f24721f544338803193e4d3c88c92d704660534118825f01163534950826b02d6062c05440e188ee0f040048053003202745e08493193619bc62b801f194a00dc15c829125e20dbc30d8a0f15d9027604e80f9006e124c00483c100a6006407081eb16da38fc44440f981c2027402980090782124c01b8291173654a4641840f04f603e2070c03703760a440dd809d00a608441e08493006e11dc00f8b9b01f203844cb8b410032041c6328cdd196a00546704107803214746568bc718ba3324337881c81f32e6c00c8211003e2d9c5a68b5d189a07fc2848b4116d5027600484930f320f0402980191a3a3ab444440938032007c5ad8bc118ae3294335894a80a700241088037175900560ff850880130024029801f0782251c04e80150c361e6400c92b91cb6067c99c829f13fd014e04e80150c36526438180090782124c01b80e3020e3f14895809300a649d48804093806e0f04004809d002a186c083912d227217a47e2870301c644ac01a87a30a3d005604e80090782024c00a80f9226e45b42058a5281f3005404e8093001200dc0dd811901f200dc004809d0376046400f835307824bdc36a812a81f30f04249803708ee007c0719139225e44ac2f7843501f2326c62b86691949005604e809300120f0400f8121002a00647bf82af26710486084840b2346041e57892f681271e6400483c10926007c5fe8093203e109c0908d2918fa006497b9136813b00241e0801f0c82041c04e8b9b226d02761e0809d02420062083c0b70162027409080090782041c00c8b9b2271041e004801f1a6204841e084930032109c2e6885b0bc210945cd912b089644d40a785770a6a3d9204ed49900120f045cd8037078200240c3801f0c82041c8cb8fd5232a0a0404e4107892600dc1e08009030e042400f86410b5211dc08381c523460a045ae840d063d041e20584350d16041c7e94187803e19045cd9137225644e4260912e8243124c5fe8fcc81f33f148958e0b2271002601b829101f2183c044801501f2183c0818399006e4ea405c82111f8600241f0859282070ac43bd808881f300dc14340098b5e005401b93a901fa0844249860f001215c404485f5080a03e412c40098c1e00dc058828d0aee16bc00a93a9017208440c38351001103e620088be81df4c3401c409d8d162d9a02fc273010900e602f8039013a000c30685f50c7a072407c40a585ba048201cc09d014a4c6414f868100be000c3068039004a0502052c05f24ea017c001809d050e163c700409d80be000c01c8085014a03bc018805d013903be1a08ccb0e7102961c583bb03ae07541de875f161e413c1e08dc300be000c3068039010a17d420c82b10a1e0cac87b80a480071a940428e690006017c8e480ef2066262414f840302060aec01c8025010a461437c90ed051248241228147875e27fc618410380be02141a08b6705023f8a077c0852392461413f805f000639a415d90ed01de425c4b987f110120bc41d891a7055a2622077d0ed010a47248c2827f1536000c3f687fd02060b7402f8039004a07dc05e400380060ae4077805f00723f3c1484003810a000c2e881b080070ab4077805f05120c54001412f87160ac2077c05f010a332c3b58e6916cd017e042814700be47243528e6916ce09d4876405f828e017c01c808501de09a40c740ef80be021400c8f691b1a051c02f8039004a021446d8f550b7a19c433a800b1fc604bc1338b0f01de444a097d23f148e04bc8b7418fa062285a0a3c19300be021400c805f07160ef41dd875f03ae14441e0803908320212081c2bb053a024c0c7405f828e096c02f90ed057646ec01c809d1656040c1428ef32225063e892821d2379051e005809d9fc605a48c2405fa87a071c0424039831e017c0808039010a43b40a3825b00fe472411687f11012038c15991cb03620b4c04e8dcb1f59017e08680b1028e4e0c14882870c1e06ac02f91a101123af40ee41aba1da02147f191cb0be2038c3bb91ba831f063c0a390ed02fe518c04292ab0031063e0429289073505fe05c807f00ee398c0404153a7de4a243df4147810a43b40058fe304e6007c5b38e69230a021408490ed00163f8c139801f16ce4dbca318641239619740a386d50ee1051e3698b4282274bdc2e7830310e1041e1408b66820717c48e540ff80fe0a1a04ac47d27b501e60038b59205d00de978807f00160a24a91809501fe00dc93b8e791cc6) (q (ReplayFast.packedGroup 6 0x2413b8009006e3f7c18c8ab71fad00de00480851f6a1ffc3f888090fe620a447d8ff101c60dbc1588fd707620bd4177865d057627a41bc40358012038c87c926323b900ae004810c804300240424015806a0f7a004c0150da61b7c00493f6803b07d469d40158042005400e80ff0c1e040a00ec015006e0a4200ac0a5003a2ad400e8b6b002a11dc2b3804f06ee4ccc0848015009e0ddc41e802a809f0074027947f1699014e340936c809f007466080148043008400e8015198201b4010c0210716319c015804f014a00241c58a0506de005423b871301864e94576404f87160e046194021814a00241c58a0507020dbc0158015006e11dc045809907de159c99982e3065a008404f8287020e0cfc5c6402188ee00541b7808b0132159c99980a500120e2c502832d00560b8c01083ef0702007402980371652062437a804e8133022c0528009071628141c0836f002a00ac00e847701322ac438980a881330dbc0158015014a00dc23b8291050e186c08382ff158d022e1b7802b003a0054052803708ee022c5618291050e186c08382ff159d022e1b7802b002a00dc23b808b01320a4404f82870c360bfc083809c81330dbc0458381071600540158789003a0294004847716862d2c0b781672522146c922833b043d022e00a8477111615942b0801d00a60632015c01d002a02940048477003e2d9ca318a05005602641b783810116027c07080cd19bd038600f8af8819b007c1f78567065a2572045c009140a11dc00f808b062203349d2801f0a4a314a045c4770115026600e801f16ce029401b8931057203f408280b701620ac414882870c1e038433282a302aa27b40be8099289e276c20840e1803a007c5b38037050e0a4430782b9016202dc08280fd014200ac00a9463128a02940048a0508ee2b7c07085ad111622643ec80f918620c4437b819b02da27b207cd463003e027c76440e1814a005400480170a4a1b64593408b91161494092402b802a007c00e8b6728c602940048a0508ee325c573898f08da0cb461c8381006e0ae415881050142199400a801f28c6251423b8291050e055435e816d0132259c932401d802a029401b8477003e0074a31802b0116325c5738ce91136225c40c881f01c203e461c838105360d946fb82f7060208c4a8b8c0881f319cc98281fa81c3518c5cc825b003e232450586f50496048c43890ad05ee349c61c408b81c2005423b808b068e222a070c02b003a518c0528009003e2b7c735936c811700ac00f80a5002a149429081250db232fa015c0e1014a002400e9463140a005401b847709321a049b6802b0c362ab41a28a350d0e0b544f1933318cd00ae00e800909325044070946304b600540528477023e03e4015808b1206005c25e861681f300240708015003e518c4a280a5140a11dc23785ad113a230434a812101f1047e00e800909321a049b680e1002a007ca318945014a281423b834708de16b444e88c10d2a03e432e814e81c30074a318015014a0ba4070868b001211dc24c8c6715c21a041ca936d1865038617480e101f3518c63340e185d20294004801d28c6281400a8477021211bc32e86910ea2199c963936d1469007600a80a5001211dc00e878901c203e4a318a05023e0ba40158349024b0024593411f8f12002423b8a0508de16b444e88c1023e0b7c7c2411f88ee047c2928bbd0cd6278c639411f993209bc5df40f9802a0294a31834708de11dc0528015003a0384a31834700122814937834d166a326416f811f11d60e0409540e181c20d1c07080a5001251fc502801d002a11dc07c81250cd6053446589e3029f30d408f8aec829b049407c80e128fe007400a80a50702232c0048a0508de04ae33589e3069e1e2423b85ad14b2225c136880311060b2488c82c503960a4c3d88e93268e31b2092c0e1014a51fc00e825b002a11dc5628bbf06862e3c08f8299173d047e6748899117a159c08f40f981c20294a3f801d04b6005423b801f05be114c16d80f9068633a45c78899117a0a645cf811f86ea1c4c95b40e1814a51fc00a801d08ee047c00c821b18ce11dc0048a05043603845d8411fa5d62bf42b28ca881f3114c2b382da81c319ac4f18344803b11dc052801501c251fc00f8cdf15f2318c1a383ee802b518c0048c610012336c00e80f9014a002423b801f02562afc1bb811f002a2e1413c4015824a0074052800902562afc08f8377002a0e048944015824a047c004801d0256029455f80f908ee144c5a48b1105264c6400a8b6e824b0074052800902562afc08f8ee3105a207c07c8a05003e24e44028b4927320a4c15980a1024a2dba08fc01d001204ac4a0811f00a600dc00f81a70dea053449c804f8496048c3b88871049a0c0c4c6804f055227fa0a6c01d001202940958abf06ee047c07c8a05003e2e14052800908ee0c8c36c86ac825703e40528009140a04ac1a382e9006e11dc1b59034825703e4004865d1945047e08f80091e7d047e05280f9003a002408f82e9148d047e00485e5140a11dc00f811f22ce221a08fc009140a17944ad87510cce19ac08f8beb26da4ce4628829316222c8208fc11f0012291c41988c1001211dc84d81218cba0d1208fc00919b5041e1218106803b00740364119824a0422036c037050e08dc148401d806e0a44143809f003a) (ReplayFast.packedGroup 6 0x354088808b12f100b6016904f005e00d401c903b005a00dc0178039148e0b9c79f4035805a00dc01a8a7a80730d9c016403596ca0b9c630402f803200b43ce804d260d00b60178035005a095479d8035144a006401c8099189d00e601a802f003220146198a5d03fa00e46338063072e01ea031c035005e319c512801914ba01b40168ea900c600e203dc07b082d018e78682b90212122432e919d093a1a04185806302060a4203dc3ab021100b601a802f00721b4c63381b5007200d401786d318ce1df4016807b082e30cc64686d9149100b601a8a25003200b41228025072e3c344ff407b806a201400c402d806a28941448035005a2892036c03500322894120802d1ec100d6587803500da0f04523406d80720bac13493d5149a0f046e1838d14f62a0450482bd0526013e32f89bc807300bc631812f005e318c587803919be0e3c73d403994fa00bc631803516ce09a49ea8c4305262c3c66e803915f2297c0844039a74239da017c025075e0574512808104060bb4036804f011a00bc66f8039103e20b447280a5053e027a01cc08105da0ebc512815d004a027403d867b0cfe00e49fe8146807346dc1678038814b0ebc054407b804a05741d78a2501020bb403d809d00da013c046802f19be0294054d3fd1d9102963898293055a4e641ab8af905ee06bc18d409d875e0204036804f05da00bc66f8713011a057404e835b05264c6465980c702ba0ebc512808100da013c176808d005e337c389809d04061e041da8835073e029204ec08105da0ebc036804f011a05bc04e8af919ae0e5c29684a322f50296076835b02960a4c9fe8c14813b0204176802f19be0ebc036804f011a05bc0b98af919a20e5c2bd848d021245fc09f8569149101ee04082ed073e05741d78a25040601b4027808d005e337c389952b082e01ec0528c15013a05bc3c089b3135e096c764814b076a408480380e5106a045ca4e8133018203b2052c2411d764ff41998cb3052605140e6409f9d9253fc7b08d8313b502760db8080805f02041d7812d082e06dc1cc808105da00bc66886d3064a39ea017c3af010201b40278717025a105c0b7839905da0234158829306b620943ef86df005e1554524408d86e60dc466f812d15f102060ae8081100a2932040c3af0102105c0ff8a7d011a028404e81191501027604683af144a057404cca130dba1b4c06d93e7097d02360468c4f150102361d78081082e05bc1b882b305264e64412881f0fbe20b43a580c914921b6412a4081875e28940ae80250102293404681088103301405d8080811b04b454083730e2629f432e83af03fe28940ae808d05ba04e409f845b14921dbc2b4860304ae4c22046c12d15020dcc38983af072e29f43c581ff144a057418d82f70e664c2c46c833f103e28f41ab829327f9020614d8381025208ec06b407b85ee0dc40b79485104a1f7c4fa810880db0e041c4815c809f30cc1768c42807301741444037806200d400c8677223e00d400c8677006221e401a8019006e19dc0188381023900de01b8035003200c40c984992822090c1e98290806f064c018803500323d8423b80370072160410080eb06aa4e944034039806a00647b08477051208c41488035146a2cac15982930d1a00e460c8c670f66338201bc367006b413c027803526a6480a01ac035006e01ec587806c806b00dc90f83c1006901ee1be93d5006901b601b804f078212846208cd9071a370c1c58e1315ee336c1ba917a806f2c3c027806d0b52480c9ea838d1b860e2c29280371e462bec8788ce0809f0e346e183c1161e013c01a806d9fde40ec1728e6e809f4fe4027805f94323382027d319052650441188ebb009e33646208af71046304a027d319052631bc01cc0370ce62c5201bc525188900d666b8a7b05ca2f2a016c05d050d00860e8805c802b00240168071021a00240428015005a01c400f80211e86391c1488b6680430054004802d00e200841568085021202c49878991074e0064004927328fe07ac71f4021801202140848015016202e449890e90c420084987803900320ac487e899105360a7c0d08925066100863108009002a43a404280b9005a01c47a1800927de00641558036802b00b4004805f005a01c400480e3009e00841568085002a526401c85f324c601b401a807b24ea0354939801880f703fc1454035809e00b400494990072038c2f9926323be112c5c0803507d614d459991da80db00244c493392632477ca008b80802b0024036930f00721ffc3fa88430be63e2c0168071010a005400c8521253a2d92036c01f16ce00b4038800900424dbc042806d144e24ec760838b02262e6a036c3d501de01ea010c0211262013c058802d0012007c0719499010a00e42f987ff24c61fc48d5880900da183415883a90cae0fc40a0406d8c9208d2010c02100da188405c82ab003101ee0b28e6080db002401680b9004201c49f78621006f006470d84cd1c4900b6004802d007239e40158009005a526401c402d87aa00dc027806d0086040400580fb0a0202e4058807b01020884016808b824e021a040c6af001501ee005807f051202e42808009044202044c8406d801202141ea806d07ce2a94194406d80fe2314004927519263cbc3e982b9010a0f5403d82a11a9e135460b404f8012023201bc009011a)))) (q (q (ReplayFast.packedGroup 6 0x1e640ff80190f020ee441a882b10621f540038cbf1e260d7423b800919a229f4497893d09b6072c2984067800e32fc00c8cef0b0e334466f8553052d001e00380670032001c03a807798de08a203acc6300ea01ac36f8cde80eb00540168007041202e48b9406780ce51fc1e44067800e00641b08007094500ee00484a2800f01dc66f858300ee337c3c98ca50b6a019c1e08c63007633440038af90ab2337400c807719be01d42a388350f961f7c0b88477001229f4a4d80a706e22d0469b8c4303aa13345e640778782318c0038af90076334400c855b00ee3292003c58500fe29f4004802d000e04c405c8a9c80ff019c66e83c118c607fc00c8075176a20d441587cb10621f542c38cdf0b0a00ec668851d199249aca22875f08ee01fc06580f30396073c050816b0262329438a8557040a143a03fc165000f0f04631858719be1614106813f07260e5c6218373000d019e01d8cd10032523457c80670a96160c6528cdf00ee0f04631407783f225d41938377087a399a033d48d03ca318c368806b19bd00ee03b8cdf0da200ec0f78067199101de01d81ef199201dca46806680ef01dc0358c6280ef3a9c01dc03b19ae14b4071808a807729f4004946318c600ec66f8a3f00ed00ee53e8015001200ec0bd886b0412005401689b119ae10a48b9880d016a02bc413407799ae0f2428d823f199101ae00c8af9007607fc3c0872d075e2eac1db8835002a29f41d68ca4807707fc3c080190e5a0ebc5d583b7106a1f7c57c89b108ee00ec8da8077197e01ac66b85250ace35c466e851b033a072c664816702ca3c0c1fb80f102ae29f4016898d021501de2b68f8080d7006401d83af0e5a46d423b81ef0aee3324a1880678a3a337201dc0a108ee2be465280a714fa00b4086402b805600b601d800b04b600b405894990a0203ec08080b9002a006403f817f1cc64304862898d0786049c8288087219a432426f842d193a1b64766403b8012005401d8c6b264e1d7c640821121e6002c087938300ee033c03389a11d51019e004800b04b6006473c8c7f106d00ee005825b1e5e006403f80091cf24bc49ad80d5201e005400f8a230076014419f8e5b2572094c16083cd0dea1dc43c78e57140218140498067027500ee7978019001239e49ad8455002a038c895901518fe00ec1ed83cf23ea44d430a84eb1a59000e381806b00060dec86882b7218d02ae5108acc815300648a0409f96ca2d3494f8e252665026600f80830062027c04c801f0106096c0188b2b038602a204cc01f010600c404c8f7a8153006402a9010814b10a424c8032813f0fe404cc01f05860264352409d80c600c47ae8114813302640dd801f038502661e08099160a00c4a488e3b00a902660e8849108ee0f043ce868529221a8c71d91050ce20064896912b227244dc04c825b06d222d445988431176233c80a927d074644ba04cc019003e01c4448876b16d22d745a68749142d025630d87051c762da2046c11b0d4d022e00c82288103029c04a407b8406031405583b680eb0154a7f406d870623f2031c031260d015602a8c2b00aa516400f8ad100a23aa45cd8063179e00c482094bf0cde0a24118829100e2206a031c0311ec101567668b9b0062018c8208ae90f0a3aa437c8bcf003e015456880c5040601440ac86ff003201b419080bf27ee153407386df19a901b600f805515a20284053952b06962bea031d2351d5101567549235173600c48208f3e80a3013c5748b9b08ee0d2c0288193275d014600f8998809f0d2c027801919c207fc0288a7f003e3374766865d00aa31141b98713272a15bc9788afa80ab3aa45cd89b702aa280a028cb9b1d9a11dc244847d29fe32d4018903c809f2e6c23b804f27ca2b42027c04f1d9a1224a7f404f88ee064a01ccc590032076c69c931f012900de06280c7178500ce00c8084805f395c1444003a5ce00648a691450c02000c38188f5218a1e8c31288af116a1e9c3dc802f1f920a4402a83f500662d9c2418074805f00643818035229a4514300802f20ca2314030941f006a002c7318019229a1c0c47a91450c021e8c31288b70fee00bc83290c5006e358c80b40378786040407d80af0db21f0201ac019225500be098806b27764312016c02f0c410066016803504b600dc00c8f8b0f4500de0168009006a096c005936f06fe02dc0588015253a10a4a089319246250f45518aaf053e49e48d086ff098e143a01ac035057200b401a86210032005400f8037282220bc5334037805a00d43108019016e00dc14e829f12620054004804f007207c49188aa3048644344bd8459055e0a42027c037005a00d43108019053a24c4069800904224a7456c92bd05b208f418d4037805a00d43108062806b00b401a801900a208c400f8985006e0054004935d073201b4156804f0e220dfc5708af91ec22844909406d805a00d4031c01900124ce498c8761264e00e2027c02d0032034c1b78009003e0a4c156871106fe4aac7638f6103e6018c76482fd1ffe013c1e84063805a0064004935d003e1a3476089451886318c60a83b502de052c197405181a60024a0882d100720ab476340398852005201bc01501a64db4029829b1bee10a400482111d8e1cdc95e898c806b00b4017d44d0ec20f041078009003e0054147839100a202c42148a5b08fe) (ReplayFast.packedGroup 6 0x10c00b8864808700ac0228043044208440168009264e1d7c9c180b1136a054a023c271193901160218211005a00241d2886d04220a3c00a40438086084400a828f005a0a1a021c02d057d00e60168068804f00b404180910db2396c43c8039002200b404187991de2378c02580271f86010c14482e11a7e473a021c4631a3e088c6948161245e0452013c04b0072011c0218045005a3bc404185b1004e02b44fc8c9c804f16c40eb81d50212009c22f842a804f084c0128a970952009c36b830b0a8a3e6a025c02d093900e60168083012200b43b1402f8d4200ba01bc02d283d00c61ee867c803b1e5c71d92b9260e058a002c01d078200540028a5d006600742488c59018e00640fe8001169a01cc07b87c70fb21f14441886118ae00c42c38c67006e317c2ab8d390a662ec41798c32806f0e5c106817b0af600dc0de813f284100de1cb81bf037a05d44c181c08063297462b8ae10062319c49b89f518be27bc619403195c200c436f8c5a8063029c09a856b1f02065c1b7832518bd0076002801d0416005452e81fd18c200045a6801900e604b4633877f0a36317401880f70f9222742d68521095e4fec62d4031802a29742928c65018a07245d8402380323f1200ed04f002a00145708a5d00022d3400c8073003a411c62b401d800a2b8463080330f922274674852518ce00746324005800a000400a8023013200dc0188a170e061e8c4368088806300543c38033092200041d787031736006401890a7114e21bc0509139087a347489740318002006424880c700622d7201bc001003200545b2803114f5008e0198015006e008c53f40378002006400a8083006e00c45b44037806600540114031868e4c0a011c00f0002020c00c8fe11521001601985a9000a0074a2c86ff0066001400e812d040e1e3400c8023077220d444f821b000a16a4a2c93f7165a15f40c885651941008e00283af000200cc5cd801d80ae43aa002c0150f1a00742d483af000200640028b9b00cd001601186f50062001471d4031802a1e3400e801904362c042a78ca1003200543c6801d0436157c58085a9193a4fec1e74023803200543c6801d0b520ebc000809f068e2c041a2401d9502080c00c83af00022dac46583b9106a1f2c00f80310066008c3cb8ca9003a00dc57e80a706da497c5e840378f2e4d52018c02300022dac10183af003e006423b8ca9119601cc1dc894d106a32dc3e58491208e00dc58e84f115fa335437984bd28aa15fc22f8542804700041d78b9b19c2007c011803119aa0fb401bcca90032336c00e94da8063008c02f800116d6213c23b8491127a031c65b40239952080c00c8001075e2e6c1dc88350f96007c57e8081196e008c018854b05aa15ac4b690410922330c3e181ef17ea438a018c01919522bf40538a0d188e0e040118203003200041d78b9b077220b4401883110322dac23588691d260bdc5e88293059627bc60c40238032080c6548001075e2e6c1dc88350f962bf40408cb70cea029c0a88a0d188e008c06f8bd0804700045b5801906d900765408ca9090e336a000c01f02b60004540801d014254ac57e80a7195100760ad85df19c2008c1d780550032007c5408203176a20d43e5819308ee00c4a488f5d1a6e2f444b78a18800300c4a488f5d00461e0401b80010f3a21e44b78667003a0dbc1588da32a0600e496c809c8073064c23b85df00460ebc02a801f003228241ac8ac6803b00c4a488f5d000225bc820803700461e042ef83af00aa007c00c83b3105a200c00e952b056628245638aef05262b6a00ec031000221e433894911eba25bc0c99041006e008c3c0847704b6007c050927d003a0e5c5048d67158d00763ce801f003200749c5926b0095000601b80230f02064c23b85df075e015400f801900720284000880500c6019e58091f480c7006403e4001804600dc031819308ee177c1d78055003200041b98067187d00060118781032611dc2ef83af00aa00c412d868500320ecc8a180a9218620b42f485a70fde1ea431185c30bfe17f46cc800100cf2c0462040638bbe0e5c59640398bbe54ac59640378046064c23b85df075e015400f801906ee34041f78835006e29ec1d68ca2806f00640118d01105a207c0c98477006252447ae85df075e015400f887912de199c01b80a105720acc1c0829327320c1461f403786ee1e0401b8a711ace2f0201bc01912ea34044168803106a07e41bb87810ade0e141d68a0d039628a453c8a4d026e0b1a011c15b209e008c570801f14ba315c0538c670ade00c400c81931eba524423b803906de0e040c08c3318c205bc820896f006e1f7201cc0310046007c0f182908047008c82785df1e7d008e0189041003e413c62b81db00661e740318bb114ba07f443c952b115a028401c8c5e800f01fc1e08c63010e024c66f807f0782318c0458007197e26c400c8ca50ad201ac10686c90dae019c1df8c4302f2176c2f389cf015e2d9c03a8c1500da008c3db824f1e4e04f4980407580fe01d404540af82f2176c045807f0f3226c44ed870c80cf01fc1e08c630126337c03581ff01163b241a386f516ce0f142d18c4307e60dcc03340938da6022e0038f52810f0e5c57c8007197e00641cc838119be0bec62140758296161c66f8799264a152c03a407f99ae001c2908cbe80eb)) (q (ReplayFast.packedGroup 6 0x2c0038019188e00f457e801d18ce0d544658fff19da2dac41686d91006330c01485171999007601182188017008c66d83c10046336c005800718ce1e2c015801915fa015c00e8cb70146057c4a6405795fa00ac0038c6712e220d43e587df0f1607f400c8ca9014e01b48238d37114e05945e881cb032a4fe451a403d8046002c66d40298056001c00c8ceb0df208c48838bd0804716a400b400b825a002c6708019025a008c65485230a3a330c666858524d600f43af80b30176015c01483fd0139008e0968019003a007c042400b803204b40058ca900da021403980750102016c0114081a91a02dc04b82b880eb009c7ce4073803204b4654806d010a04c40138a90801701c4a46800b072e01cc158405b825a4e84005805b1ffd01ce09681432a55016e37a805a8017002ca4693a1003204b40038cc318ce2dac015807311960014654803100da196c7e4833907ae2aaa01ec03113f100ce019873d0e821b4c01e809309d61b6c365858309ea162406c804300ea259463b808102120022040c6d317d2020412e4093806601dc7448019145d01de3698a38807b17d40f04033807a00ec019403d807a01da047cdeb0e8a0ac2000c0010821001e0008006811b000425f408b80020a52041c001014101fe00088aa80fb00045c440778002020a036c00100f901960008d3080bb00042d24055800231f2026c0011861012e000863c803f000400f40458002343201dc001007600f63a28579236500c600285f9297a5264018930d0bf23fdca58809a8063114498685f929621bb200ec00100fd006e0008640801300040044017800201da008c04b0cb2010a002c005002e453a002d0d3000a3f4400883d500361364270916922d61ae417c802122ea0dec04b8888803700040028fd100ba434c8b691750dcd005e9868011811e0036837801122da003404591550c0244e400b90d2801b00348a740119b4e44e4869914f00021cec0084017807a1c149dd401180ba45b2006d06f0016096c78490d2800b05a489c40018002003404c80bd0022006c0528251000a005a00dc099001a0f04000801c801b004400d800d0032030200dc0310c364864000801b00620a0c1b140318036005c008800d00021a1401881bb081610fc8b6827d01d2024a018c00d0032222200dc0170022003404c8f930376524400680110132005c7c981bb00362b5c00680c31f71006e00680110132005c7c981bb1e2e000404a40178022000400b80dd014a0f0404c800d00362fa400eca5300da008a00dc0110002005c06e80a50f3a16d404c8033001a0894a658031140d005e04c8011001a02f400c8430802300440228001009a005c0f4800525a5005e0088045013219d41e581bb0036005c239401b8c1a027c0d44017808a026400883cb0cea00040dd88db006602f400681d903ce4f5c0f88ac90892098402a877125ed00460228099002e0064032801b002201140008099002e01941e5808d0036007400c90411946329c28c847080cb011400080172082089403281f1074202e491c8054800b11dc002408d808a117c3524065813214aa022c00d1a3900c6006826280370f2c000801d00a900460068c84801f0c4c01a400d8002002c006800f0f2e3fa4006800f00224c3c1e540118f2e000492f801d0c6200c435d808c801b0004a4c801b0022003411c40118032526400884d5225635fc860401b8d4a11dca4894990796004426a80010d0a006400288ef0156487443c912b2272516419b84ff0a16273489783d90baa530a008d38b0036004400c839d1521006e006801900464fdc0069139225600045a7806d0dca112c68c4011879600046c68f6927ee1e744b781770022006c022806527e1030e7c4843d1f65030689c9015087a44ba01ac0351cf2008a05fc00b152102f611283ca80a30ebc02840b980322b4a043c199010d028e07a80a2813f1c2c04f40b7834600da05ad00521a2431425590c68163122c054404180820f1c2248fe680e72dac039802a80830f1c2218f94807f0854020803e80ef0064004c00900ed02be0048fc0815b002420a40a9801254ca00ac0150ee5028600482cc813f00540d940978012025a04ec0151e4d016e00a805a80df0054037409380121722032c00900c902460048b2a8117002448e4087802a0cd2041c00918dd0206004955c80ff0024854407d8012429203ac015061101b6004886e80d700543944069802a27fa033c01514a1018e004937080bf002473e4057802a51aa029c0091c2d012e00a8980808b002405e4043802a179a016c00914b900ae0048a80804b0024543401f8012127200bc675098900560128009a8c6010c00a801f0056288c00b804500121b7c30a4009803e010c03f8015090a02e48cd8009008600540f8801f01a2074c1cc8429003244a41b88c4100a608ac5e58ccb067a094a004c019005a00243d58406808b005400f8a230da6014200bc0150086007c0158a5b144602c405b8045002e014419f838704a5005e022802b005a1eac12d8019002e13546054045802a010c00f807f005602e40228a2314b6466c05880b7014200640f88347060e20d43ef801709aa015c025930f0f45015e65491f5079e25d44bd83f71941012e00f804300fe005405c80a1090a0b544b58381224501166ff84850995005e01580b90032) (q (ReplayFast.packedGroup 5 0x24001800f001600b4006825b000201f400284d509f21cbc68b400f80060a241488061006d002618c800280030004007805d00aa17d40048042801f00040094009887600e2000c0010c5e000c03483190061000e00c800302ce003a000c0010dae1b641f482908003096c38182910012024400c800700010026148801900121e6420940138f4600e2000c0010169004600090d0801f0004828400d8002430a001d0c10003003c0018287001a000400880170635004618c8003052200b4009825b007e089c3fa8843000e0052006c013002200b400187d104b6089c3fa8843001a0a1c307801f0112019c32282b2801b000c00680158006006458c8fc8802700a4009801500060a1c00bc0490161005615c8013863200a2008c00305210006007800305220a1c30786bb0bea010c18a82b10ef20002007c003007214ac43685f50095001e00c800700120014008802a801b01047ca40038006008458d8036800739e401080910572005c00887d30042024400183c10026003c00c8023001a0d5432e804c801f3ca4007401386de005c3e980390042005400183c11ec200cc00e80191ec2024450182b329f2004a00ec1090039005600b83c1004202443e98003004a006463d8019000e09940278014804b00840848c570076099200ec4770fa600e4008807f18ae003c1a5804500f60092001c091004e000c00c801c801f1f4c0388035001e2442001cd3f007200bc00c800280771f4c038837b00a200d201cc0190072022c002403980221b4c36f89948067005c008800b000e0064002865d178100c63bc82b0805b369c91c800080571974005402982d21022011c03119090056244802c802700c444440118026004436f80af189d004636f86dd07c6004436e80130e7a008c01d86d3071e1b7c3c98587003e078403781a5008e265c37f806b1d523c7402f803903da0a4401440118d9a1b74009802300761b4c1c786df0b0e007c10b806f034a265c02c86ff0df623a4794801116b21454046401387324f2c3c98747002a1b7c2c3801327ea018c40840138f260e6495693cb0e8e0c9400a86df0b0e00cc15a8deb2766004c1f2842b005500ce3c983990e8e1c6c9e580151e0100ae0238078802b0e6436f80230f26161c3a3871b0dba0054015803300a60e7418d92fd049a021a019c2b500570e6436e87930e8e4f3c55e858705720a7438c805300c60c6c97e814927fd00a604180be8047506c2c180770da6506c2c1853f0f26161c366808f00462fa402f805309a248dc0eb803307fe265a011c3990b0e02b200ec0311391002e0118cdb07820074005835511963ffc1878b6a803b) (ReplayFast.packedGroup 1 0xc80010006006c00880030002001c0324003800a04b400182dd189e0e6405440058032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33246 : (runProg 6 (evenMask 217) (s33246,get4 s33246 0) p33246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h12 h36 h44 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z6898,(R u1 Z3 1)⟩,⟨(R u15 (R u12 Z765 12) 15),Z4732,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1812 u100 100),(R (R Z5598 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3729,(R Z7114 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z989,(R (R Z4867 u36 36) u100 100),Z989,Z989⟩,⟨Z2039,Z5735,Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z4008,(R (R Z7308 u88 88) u92 92),Z390⟩,⟨(R u90 Z1262 90),(R Z5158 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2191 44),(R Z5805 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3068,Z6536,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),Z4508,(R Z7643 u92 92),(R u79 Z658 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5303,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2384,Z5999,Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z6702 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R Z6959 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4782,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R Z5621 u102 102),Z1917,Z1917⟩,⟨(R Z2668 u36 36),Z6158,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z247,Z3763,Z7146,Z247⟩,⟨(R u86 Z1057 86),Z4896,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2081 u100 100),(R (R (R Z5756 u36 36) u100 100) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2906 u118 118),(R Z6364 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4048,(R Z7427 u92 92),(R u65 Z440 65)⟩,⟨Z1344,Z5188,Z1344,Z1344⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5830,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3162 127),(R Z6563 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R (R Z4560 u36 36) u100 100),(R (R Z7683 u92 92) u118 118),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5444 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6032,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z6737,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7012,(R u1 Z45 1)⟩,⟨Z948,Z4831,Z948,Z948⟩,⟨Z1936,(R (R Z5668 u36 36) u100 100),Z1936,Z1936⟩,⟨(R Z2698 u100 100),(R Z6195 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u15 Z302 15)⟩,⟨Z1135,Z5070,Z1135,Z1135⟩,⟨Z2113,(R (R Z5772 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u113 Z2955 113),Z6412,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4238,(R Z7519 u88 88),(R u90 Z505 90)⟩,⟨Z1401,Z5245,Z1401,Z1401⟩,⟨Z2342,Z5860,Z2342,Z2342⟩,⟨(R u122 Z3215 122),Z6603,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z722,(R Z4597 u102 102),Z7744,Z722⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R Z5464 u36 36) u100 100) u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2511 49),Z6067,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z6776,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R (R Z7083 u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z973,Z4851,Z973,Z973⟩,⟨Z2006,(R (R Z5713 u36 36) u100 100),Z2006,Z2006⟩,⟨(R Z2775 u22 22),(R Z6224 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z349,Z3879,(R (R Z7232 u82 82) u92 92),Z349⟩,⟨Z1190,(R (R Z5138 u36 36) u100 100),Z1190,Z1190⟩,⟨(R u44 Z2147 44),(R (R Z5788 u36 36) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 (R u90 Z3011 90) 122),(R Z6468 u92 92),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4438,(R Z7548 u88 88),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1490,(R (R Z5271 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2361,Z5966,Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z6644,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4652,Z7799,(R u79 Z748 79)⟩,⟨Z1737,Z5491,Z1737,Z1737⟩,⟨(R u113 Z2536 113),(R Z6103 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,Z6840,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z6907 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R Z4758 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5605,Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6135,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,Z7120,(R u1 Z201 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4877,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2046,Z5740,Z2046,Z2046⟩,⟨Z2871,Z6282,Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),Z4018,(R Z7333 u92 92),(R Z400 u88 88)⟩,⟨(R u90 Z1268 90),(R Z5163 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2235,(R Z5811 u102 102),Z2235,Z2235⟩,⟨(R u122 Z3099 122),Z6542,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z671,(R (R Z4516 u36 36) u100 100),(R Z7648 u92 92),Z671⟩,⟨(R u86 Z1535 86),Z5309,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2393,Z6007,Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R Z6714 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R Z6976 u92 92),(R u65 Z31 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4803 u36 36) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1922 u102 102),Z5636,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2673 u36 36),(R Z6163 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z269,Z3771,(R Z7156 u118 118),Z269⟩,⟨Z1065,Z4901,Z1065,Z1065⟩,⟨Z2086,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2086,Z2086⟩,⟨(R Z2910 u88 88),(R Z6370 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4158,(R (R Z7501 u88 88) u92 92),(R u65 Z449 65)⟩,⟨Z1362,Z5210,Z1362,Z1362⟩,⟨Z2295,Z5839,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6576,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,(R (R Z4572 u36 36) u100 100),(R Z7695 u118 118),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5450,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z6039,Z2454,Z2454⟩,⟨Z3320,(R Z6746 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7019,(R u65 Z66 65)⟩,⟨Z952,Z4837,Z952,Z952⟩,⟨Z1940,(R Z5674 u102 102),Z1940,Z1940⟩,⟨(R u49 Z2707 49),(R Z6202 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R (R Z7207 u82 82) u88 88),(R u15 Z315 15)⟩,⟨Z1154,Z5098,Z1154,Z1154⟩,⟨Z2125,(R (R Z5776 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6442 u118 118),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4330 u36 36) u100 100),(R Z7524 u88 88),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨Z2347,Z5872,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z6618,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4616 u102 102),Z7751,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5468 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6075,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z6796 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7088 u88 88),(R u65 Z128 65)⟩,⟨Z977,Z4855,Z977,Z977⟩,⟨Z2016,(R Z5717 u102 102),Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R Z6240 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z365,Z3884,(R Z7241 u82 82),Z365⟩,⟨Z1200,Z5146,Z1200,Z1200⟩,⟨Z2167,(R Z5792 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3024 63),(R Z6478 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4462,(R (R Z7555 u88 88) u118 118),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1496,(R (R Z5275 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2365,Z5978,Z2365,Z2365⟩,⟨(R u127 Z3254 127),Z6660,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4680,Z7812,(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),Z5503,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,Z6856,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z6920 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z4766,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1892,(R (R Z5610 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2632 113),Z6140,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,Z7125,(R u65 Z226 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4881,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,⟨Z2880,(R Z6294 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z404 u88 88),Z4032,Z7346,(R Z404 u88 88)⟩,⟨Z1287,Z5169,Z1287,Z1287⟩,⟨(R Z2240 u108 108),(R Z5816 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),Z6548,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,Z4544,(R (R Z7658 u92 92) u118 118),Z690⟩,⟨(R u86 Z1540 86),(R (R Z5433 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2398 u102 102),Z6016,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3292 127),Z6721,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z6993,(R u1 Z37 1)⟩,⟨Z917,Z4807,Z917,Z917⟩,⟨Z1928,Z5650,Z1928,Z1928⟩,⟨Z2684,(R Z6174 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u86 Z276 86),Z3794,(R Z7170 u118 118),(R u86 Z276 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5061,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2102,(R (R Z5764 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u49 Z2927 49),(R Z6378 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4184,(R (R Z7505 u88 88) u92 92),Z459⟩,⟨Z1382,Z5218,Z1382,Z1382⟩,⟨Z2318,Z5849,Z2318,Z2318⟩,⟨(R Z3198 u58 58),Z6587,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z714,(R (R Z4578 u36 36) u100 100),Z7714,Z714⟩,⟨Z1617,(R (R Z5454 u36 36) u100 100),Z1617,Z1617⟩,⟨Z2495,Z6050,Z2495,Z2495⟩,⟨Z3326,(R Z6754 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R (R Z7039 u82 82) u88 88),Z88⟩,⟨Z964,Z4842,Z964,Z964⟩,⟨Z1944,Z5703,Z1944,Z1944⟩,⟨(R u113 Z2739 113),(R Z6210 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3862,(R (R Z7212 u82 82) u88 88),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5116,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R (R Z5780 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u122 Z3003 122),(R Z6455 u92 92),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R Z7532 u88 88),(R u79 Z550 79)⟩,⟨Z1452,Z5261,Z1452,Z1452⟩,⟨Z2352,Z5942,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z6623 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4630,Z7763,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5472 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6086,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R Z6804 u88 88) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3694,(R Z7095 u92 92),Z141⟩,⟨Z981,(R (R (R Z4859 u36 36) u100 100) u102 102),Z981,Z981⟩,⟨Z2027,(R Z5722 u102 102),Z2027,Z2027⟩,⟨(R u127 Z2834 127),Z6250,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z374,Z3980,(R (R Z7255 u82 82) u118 118),Z374⟩,⟨(R Z1204 u22 22),(R (R Z5150 u36 36) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2171,(R Z5797 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3049 127),(R Z6484 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4480 u102 102),(R Z7568 u92 92),(R u15 Z622 15)⟩,⟨Z1503,(R Z5283 u102 102),Z1503,Z1503⟩,⟨Z2369,(R Z5984 u92 92),Z2369,Z2369⟩,⟨(R u127 Z3258 127),(R Z6666 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4704,(R Z7830 u118 118),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5507,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2548 49),(R Z6116 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R Z6867 u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z6951 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R (R Z5616 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7131,(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),Z4890,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5752,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2884,(R Z6350 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z415 1),Z4040,Z7380,(R u1 Z415 1)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5178,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u44 Z2248 44),Z5825,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3151 127),Z6558,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,Z4552,(R Z7669 u92 92),Z694⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5440,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R Z6729 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z6999 u118 118),(R u1 Z41 1)⟩,⟨Z938,Z4812,Z938,Z938⟩,⟨Z1932,Z5660,Z1932,Z1932⟩,⟨(R Z2694 u100 100),(R (R Z6187 u82 82) u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u86 Z287 86),Z3810,(R Z7180 u82 82),(R u86 Z287 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5066,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2108,(R (R Z5768 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6394 u88 88) u118 118),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4212,(R (R (R Z7510 u88 88) u92 92) u118 118),(R u90 Z491 90)⟩,⟨(R Z1392 u92 92),Z5235,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2328,Z5856,Z2328,Z2328⟩,⟨(R Z3202 u58 58),Z6592,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z718,(R (R Z4584 u36 36) u100 100),Z7733,Z718⟩,⟨Z1631,Z5460,Z1631,Z1631⟩,⟨(R Z2503 u108 108),Z6058,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3357,(R (R Z6762 u82 82) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,(R Z7043 u82 82),(R u1 Z102 1)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨Z1980,(R (R Z5709 u36 36) u100 100),Z1980,Z1980⟩,⟨(R Z2750 u118 118),(R Z6219 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R (R Z7228 u82 82) u92 92),(R u79 Z341 79)⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u44 Z2138 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6460 u92 92),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4424,(R Z7542 u88 88),(R u79 Z557 79)⟩,⟨Z1470,Z5267,Z1470,Z1470⟩,⟨Z2357,Z5959,Z2357,Z2357⟩,⟨(R u63 Z3244 63),Z6638,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4640,(R Z7774 u118 118),(R u79 Z744 79)⟩,⟨(R Z1733 u36 36),(R Z5479 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2532 113),Z6092,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z6825 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z179,Z3703,(R Z7108 u92 92),Z179⟩,⟨Z985,(R (R Z4863 u36 36) u100 100),Z985,Z985⟩,⟨Z2032,Z5727,Z2032,Z2032⟩,⟨(R u127 Z2846 127),Z6262,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z379,Z4000,(R Z7274 u82 82),Z379⟩,⟨Z1251,(R (R Z5154 u36 36) u100 100),Z1251,Z1251⟩,⟨(R u122 Z2181 122),(R Z5801 u102 102),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3057 127),Z6495,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R Z7635 u92 92),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5296,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2377,Z5994,Z2377,Z2377⟩,⟨(R u127 Z3263 127),Z6691,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4716,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5589 u102 102),Z1791,Z1791⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6122 u92 92),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3498,(R Z6889 u92 92),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z6899 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4753,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R Z5599 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z6131,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3733,(R (R Z7116 u92 92) u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z990,(R Z4872 u102 102),Z990,Z990⟩,⟨Z2040,Z5736,Z2040,Z2040⟩,⟨Z2855,Z6278,Z2855,Z2855⟩⟩,⟨⟨Z392,(R (R Z4010 u36 36) u100 100),(R Z7310 u88 88),Z392⟩,⟨(R u90 Z1264 90),(R Z5159 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2209,(R Z5806 u102 102),Z2209,Z2209⟩,⟨Z3071,Z6538,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R Z7644 u92 92),(R u79 Z659 79)⟩,⟨(R u90 Z1532 90),Z5306,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2386,Z6000,Z2386,Z2386⟩,⟨(R u63 Z3269 63),(R Z6703 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z6972 u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4800,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5622 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2670 u36 36),Z6159,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z249,Z3764,Z7149,Z249⟩,⟨(R u86 Z1058 86),Z4898,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5757 u36 36) u100 100) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6366 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4150 u36 36) u100 100),Z7437,(R u65 Z441 65)⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5831,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u127 Z3163 127),(R Z6564 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,(R (R Z4562 u36 36) u100 100),(R (R Z7685 u92 92) u118 118),Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5445 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3316,Z6738,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7013,(R u65 Z62 65)⟩,⟨Z949,Z4834,Z949,Z949⟩,⟨Z1937,(R (R Z5669 u36 36) u100 100),Z1937,Z1937⟩,⟨(R Z2699 u100 100),(R Z6198 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R (R Z7204 u82 82) u88 88),(R u15 Z305 15)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨Z2116,(R (R Z5773 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z6414,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4240,(R (R Z7520 u88 88) u118 118),(R Z507 u76 76)⟩,⟨(R u12 Z1402 12),Z5246,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2343,Z5861,Z2343,Z2343⟩,⟨(R u122 Z3216 122),Z6608,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z723,(R Z4606 u102 102),Z7745,Z723⟩,⟨Z1659,(R (R Z5465 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2514 49),Z6068,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,(R Z6777 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R Z7084 u88 88),(R u65 Z118 65)⟩,⟨Z974,Z4852,Z974,Z974⟩,⟨Z2007,(R (R Z5714 u36 36) u100 100),Z2007,Z2007⟩,⟨(R Z2776 u22 22),(R (R Z6226 u82 82) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z353,Z3880,(R (R Z7234 u82 82) u92 92),Z353⟩,⟨Z1191,(R Z5139 u102 102),Z1191,Z1191⟩,⟨(R u44 Z2149 44),(R Z5789 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3012 122),(R Z6470 u92 92),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u12 Z579 12),Z4440,(R Z7549 u88 88),(R u12 Z579 12)⟩,⟨Z1491,(R (R Z5272 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2362,Z5968,Z2362,Z2362⟩,⟨(R u127 Z3251 127),(R Z6646 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4660,Z7800,(R u79 Z749 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5495,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),(R Z6104 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z6841,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3553,(R Z6909 u82 82),(R u1 Z10 1)⟩,⟨(R u79 Z787 79),Z4760,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u113 Z2622 113),Z6136,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,Z7121,(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4878,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨Z2872,(R Z6286 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z401,Z4020,(R Z7336 u92 92),Z401⟩,⟨Z1273,(R Z5164 u102 102),Z1273,Z1273⟩,⟨(R Z2236 u108 108),(R Z5812 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3108 122),Z6543,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z676,Z4522,(R Z7649 u92 92),Z676⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5310,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2395 u102 102),Z6008,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3273 63),Z6715,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6978 u92 92),(R u65 Z32 65)⟩,⟨(R Z887 u22 22),(R Z4804 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1923,Z5637,Z1923,Z1923⟩,⟨Z2678,(R Z6164 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R Z270 u22 22),Z3773,Z7159,(R Z270 u22 22)⟩,⟨Z1075,Z4902,Z1075,Z1075⟩,⟨Z2089,(R (R Z5761 u36 36) u100 100),Z2089,Z2089⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6371 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R (R Z7502 u88 88) u92 92),(R u65 Z450 65)⟩,⟨Z1363,Z5211,Z1363,Z1363⟩,⟨Z2300,Z5840,Z2300,Z2300⟩,⟨Z3175,Z6578,Z3175,Z3175⟩⟩,⟨⟨Z709,(R (R Z4574 u36 36) u100 100),Z7698,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5451,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u44 Z2465 44),Z6040,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3323,(R Z6748 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7020 u118 118),(R u65 Z68 65)⟩,⟨Z960,Z4838,Z960,Z960⟩,⟨Z1941,(R Z5678 u102 102),Z1941,Z1941⟩,⟨(R u49 Z2717 49),(R Z6203 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3857,(R (R Z7208 u82 82) u88 88),(R u15 Z318 15)⟩,⟨Z1155,Z5099,Z1155,Z1155⟩,⟨Z2130,(R (R Z5777 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u122 Z2997 122),(R Z6443 u118 118),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4332 u36 36) u100 100),(R Z7527 u88 88),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1413 12),Z5257,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2348,Z5879,Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z6619,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4620 u102 102),(R Z7752 u118 118),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5469 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6078,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z6799 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R Z7091 u88 88),(R u65 Z129 65)⟩,⟨Z978,Z4856,Z978,Z978⟩,⟨Z2022,(R Z5719 u102 102),Z2022,Z2022⟩,⟨(R u63 Z2815 63),Z6244,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3885,(R Z7249 u82 82),Z366⟩,⟨Z1201,Z5147,Z1201,Z1201⟩,⟨(R u122 Z2168 122),(R Z5794 u102 102),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3025 63),(R Z6479 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z586 12),Z4464,(R (R Z7562 u88 88) u118 118),(R u12 Z586 12)⟩,⟨Z1497,(R (R Z5276 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2366,Z5979,Z2366,Z2366⟩,⟨(R u127 Z3255 127),Z6662,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4688,(R Z7813 u118 118),(R u79 Z753 79)⟩,⟨(R Z1763 u102 102),Z5504,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z6110,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z6860,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,Z6929,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z4769,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1893,(R (R Z5613 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2633 113),Z6143,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,(R Z7126 u118 118),(R u65 Z227 65)⟩,⟨Z1023,Z4882,Z1023,Z1023⟩,⟨Z2065,Z5749,Z2065,Z2065⟩,⟨Z2881,Z6310,Z2881,Z2881⟩⟩,⟨⟨(R Z405 u88 88),Z4034,Z7355,(R Z405 u88 88)⟩,⟨(R u90 Z1320 90),Z5173,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,Z5817,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6554,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,Z4546,(R Z7660 u92 92),Z691⟩,⟨(R u86 Z1541 86),(R Z5434 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2399 u102 102),Z6018,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3293 127),Z6723,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z6994,(R u1 Z38 1)⟩,⟨Z922,Z4809,Z922,Z922⟩,⟨Z1929,(R (R Z5653 u36 36) u100 100),Z1929,Z1929⟩,⟨Z2686,(R (R Z6178 u82 82) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u86 Z281 86),Z3795,(R (R Z7174 u82 82) u88 88),(R u86 Z281 86)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5062,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2104,(R (R Z5765 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z6380 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u12 Z470 12),Z4188,(R (R Z7506 u88 88) u92 92),(R u12 Z470 12)⟩,⟨(R Z1388 u92 92),Z5219,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨(R Z3199 u58 58),Z6588,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z715,(R (R Z4579 u36 36) u100 100),Z7715,Z715⟩,⟨Z1628,(R Z5455 u102 102),Z1628,Z1628⟩,⟨Z2496,Z6051,Z2496,Z2496⟩,⟨Z3327,(R Z6756 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R Z7040 u82 82),(R u1 Z91 1)⟩,⟨Z965,Z4843,Z965,Z965⟩,⟨Z1948,Z5705,Z1948,Z1948⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R (R Z5117 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,(R (R Z5781 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6456 u92 92),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R Z7536 u88 88),(R u79 Z551 79)⟩,⟨Z1464,Z5264,Z1464,Z1464⟩,⟨Z2354,Z5954,Z2354,Z2354⟩,⟨(R u63 Z3239 63),(R Z6624 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R Z7764 u118 118),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6087,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z6819 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3697,Z7097,(R u12 Z158 12)⟩,⟨Z982,(R (R Z4860 u36 36) u100 100),Z982,Z982⟩,⟨Z2028,(R Z5723 u102 102),Z2028,Z2028⟩,⟨(R u127 Z2837 127),Z6254,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z376,Z3990,(R Z7265 u82 82),Z376⟩,⟨(R Z1205 u22 22),(R (R Z5151 u36 36) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u122 Z2172 122),(R Z5798 u102 102),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3050 127),(R (R Z6486 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,Z7581,(R u15 Z634 15)⟩,⟨Z1504,(R Z5284 u102 102),Z1504,Z1504⟩,⟨Z2370,Z5986,Z2370,Z2370⟩,⟨(R u127 Z3259 127),(R Z6667 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R Z1787 u36 36),Z5508,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2551 49),Z6118,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z6881 u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z6952 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4776,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5618 u102 102),Z1911,Z1911⟩,⟨Z2647,Z6148,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3760,Z7133,(R u65 Z238 65)⟩,⟨(R u86 Z1051 86),Z4891,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5753 u36 36) u100 100) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2885,(R (R Z6354 u88 88) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z426 1),Z4042,(R Z7404 u88 88),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5179,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5826,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3152 127),Z6559,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7670 u92 92),Z695⟩,⟨(R u86 Z1546 86),Z5441,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6731 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7001,(R u1 Z42 1)⟩,⟨Z939,Z4827,Z939,Z939⟩,⟨Z1933,Z5661,Z1933,Z1933⟩,⟨Z2695,(R Z6190 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u86 Z290 86),Z3813,(R Z7181 u82 82),(R u86 Z290 86)⟩,⟨Z1129,Z5067,Z1129,Z1129⟩,⟨Z2109,(R (R Z5769 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6395 u88 88) u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4214 u36 36) u100 100),(R Z7512 u88 88),(R u90 Z495 90)⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨Z2329,Z5857,Z2329,Z2329⟩,⟨(R Z3203 u58 58),(R Z6594 u118 118),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z719,(R (R Z4588 u36 36) u100 100),Z7734,Z719⟩,⟨(R (R Z1653 u88 88) u92 92),Z5461,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2504,Z6062,Z2504,Z2504⟩,⟨Z3359,(R Z6765 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7057,(R u1 Z104 1)⟩,⟨Z970,Z4848,Z970,Z970⟩,⟨Z2001,(R (R Z5710 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2756,(R Z6220 u82 82),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R (R Z7229 u82 82) u92 92),(R u79 Z343 79)⟩,⟨Z1187,(R (R Z5128 u36 36) u100 100),Z1187,Z1187⟩,⟨(R u44 Z2140 44),(R (R Z5785 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3008 122),(R Z6462 u92 92),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4426,(R Z7543 u88 88),(R Z562 u76 76)⟩,⟨Z1471,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1471,Z1471⟩,⟨Z2358,Z5960,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6639,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4644,Z7776,(R u79 Z745 79)⟩,⟨(R Z1734 u36 36),Z5484,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2533 113),(R Z6094 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R Z6826 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3704,(R Z7110 u92 92),(R Z188 u76 76)⟩,⟨Z986,(R (R Z4864 u36 36) u100 100),Z986,Z986⟩,⟨Z2033,Z5728,Z2033,Z2033⟩,⟨(R u127 Z2847 127),Z6264,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z4002,(R Z7275 u82 82),Z380⟩,⟨Z1254,(R (R Z5155 u36 36) u100 100),Z1254,Z1254⟩,⟨(R u122 Z2182 122),(R Z5802 u102 102),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3061 127),Z6499,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R Z7636 u92 92),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5297,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2378,Z5995,Z2378,Z2378⟩,⟨(R u63 Z3265 63),Z6692,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4720,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5591,Z1808,Z1808⟩,⟨Z2594,(R Z6123 u92 92),Z2594,Z2594⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R (R Z6903 u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4756,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),Z5601,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),Z6132,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3735,Z7118,(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R Z4873 u102 102),Z1006,Z1006⟩,⟨Z2044,Z5737,Z2044,Z2044⟩,⟨Z2859,Z6279,Z2859,Z2859⟩⟩,⟨⟨Z394,(R (R Z4012 u36 36) u100 100),(R Z7313 u88 88),Z394⟩,⟨(R u90 Z1265 90),(R Z5160 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2229,(R Z5807 u102 102),Z2229,Z2229⟩,⟨(R u44 Z3091 44),Z6539,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4514 u36 36) u100 100),(R Z7645 u92 92),(R u79 Z660 79)⟩,⟨(R u90 Z1533 90),Z5307,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2387,Z6003,Z2387,Z2387⟩,⟨(R u63 Z3270 63),(R Z6704 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z6974 u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4801,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5623 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2671 u36 36),Z6160,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z256,Z3765,(R Z7150 u118 118),Z256⟩,⟨(R u86 Z1059 86),Z4899,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6367 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u36 36) u100 100),Z7446,(R u65 Z446 65)⟩,⟨Z1356,Z5191,Z1356,Z1356⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5835,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3164 127),Z6571,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,(R (R Z4564 u36 36) u100 100),Z7689,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5447,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z6741,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7014 u118 118),(R u65 Z63 65)⟩,⟨Z950,Z4835,Z950,Z950⟩,⟨Z1938,(R (R Z5670 u36 36) u100 100),Z1938,Z1938⟩,⟨Z2700,(R Z6199 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R (R Z7205 u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1151,Z5091,Z1151,Z1151⟩,⟨Z2121,(R (R Z5774 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6415,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4244,(R Z7522 u88 88),Z512⟩,⟨(R u12 Z1404 12),Z5247,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2344,Z5869,Z2344,Z2344⟩,⟨(R u122 Z3222 122),Z6615,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4608 u102 102),(R Z7746 u118 118),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5466 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R (R Z6794 u88 88) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z7085 u88 88),(R u65 Z126 65)⟩,⟨Z975,Z4853,Z975,Z975⟩,⟨Z2009,(R (R Z5715 u36 36) u100 100),Z2009,Z2009⟩,⟨(R Z2778 u22 22),(R (R Z6227 u82 82) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z356,Z3881,(R (R Z7235 u82 82) u92 92),Z356⟩,⟨Z1192,Z5144,Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R Z5790 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,(R Z6471 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4454,(R (R Z7550 u88 88) u118 118),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1494,(R (R Z5273 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2363,Z5970,Z2363,Z2363⟩,⟨(R u127 Z3252 127),(R Z6647 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4668,(R Z7801 u118 118),(R u79 Z750 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5496,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6106,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,Z6845,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z6910 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,Z5607,Z1873,Z1873⟩,⟨(R u113 Z2623 113),Z6138,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,Z7122,(R u65 Z221 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4879,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z2051 u36 36),Z5742,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2875,(R Z6287 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R Z402 u88 88),Z4024,(R Z7340 u92 92),(R Z402 u88 88)⟩,⟨Z1277,Z5166,Z1277,Z1277⟩,⟨(R Z2237 u108 108),(R Z5814 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6546,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z688,Z4538,(R (R Z7650 u92 92) u118 118),Z688⟩,⟨(R u90 Z1538 90),Z5431,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2396 u102 102),Z6014,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3274 63),(R Z6717 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z6979 u92 92),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),Z4805,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1925,Z5639,Z1925,Z1925⟩,⟨Z2680,(R Z6170 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R Z272 u22 22),Z3774,(R Z7161 u118 118),(R Z272 u22 22)⟩,⟨(R u86 Z1110 86),Z4903,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2095,(R (R Z5762 u36 36) u100 100),Z2095,Z2095⟩,⟨Z2912,(R Z6372 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R (R Z7503 u88 88) u92 92),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5212 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2313,Z5842,Z2313,Z2313⟩,⟨Z3177,Z6579,Z3177,Z3177⟩⟩,⟨⟨Z711,(R (R Z4576 u36 36) u100 100),Z7705,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5452,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z6042,Z2478,Z2478⟩,⟨Z3324,(R (R Z6750 u82 82) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7031,(R u65 Z70 65)⟩,⟨Z961,(R (R Z4839 u36 36) u100 100),Z961,Z961⟩,⟨Z1942,Z5694,Z1942,Z1942⟩,⟨(R u49 Z2719 49),(R Z6204 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R (R Z7209 u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1167,Z5100,Z1167,Z1167⟩,⟨Z2131,(R (R Z5778 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6444 u118 118),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4356,(R Z7528 u88 88),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1414 12),(R (R Z5258 u36 36) u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2350,Z5882,Z2350,Z2350⟩,⟨(R u63 Z3235 63),Z6620,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4622,Z7755,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5470 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),Z6079,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R Z6802 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R Z7092 u88 88),(R u65 Z130 65)⟩,⟨Z979,Z4857,Z979,Z979⟩,⟨Z2024,(R Z5720 u102 102),Z2024,Z2024⟩,⟨(R u63 Z2821 63),(R Z6246 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z369,Z3886,(R Z7250 u82 82),Z369⟩,⟨Z1202,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1202,Z1202⟩,⟨Z2169,(R Z5795 u102 102),Z2169,Z2169⟩,⟨Z3042,(R Z6482 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z618,Z4468,(R (R Z7564 u88 88) u118 118),Z618⟩,⟨Z1499,(R Z5277 u102 102),Z1499,Z1499⟩,⟨Z2367,(R Z5982 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3256 127),Z6663,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4692,(R Z7815 u118 118),(R u79 Z754 79)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R Z6114 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z6861 u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R (R Z6947 u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),Z4773,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1894,(R (R Z5614 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u113 Z2634 113),Z6144,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7129,(R u65 Z232 65)⟩,⟨Z1037,Z4883,Z1037,Z1037⟩,⟨Z2066,Z5750,Z2066,Z2066⟩,⟨Z2882,Z6311,Z2882,Z2882⟩⟩,⟨⟨Z406,Z4036,Z7359,Z406⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5174,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u44 Z2243 44),Z5819,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3136 63),Z6555,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z692,Z4548,(R Z7664 u92 92),Z692⟩,⟨Z1542,Z5436,Z1542,Z1542⟩,⟨(R Z2400 u102 102),Z6019,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3294 127),Z6724,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z6997,(R u1 Z39 1)⟩,⟨Z934,Z4810,Z934,Z934⟩,⟨Z1930,(R Z5654 u102 102),Z1930,Z1930⟩,⟨Z2688,(R Z6182 u82 82),Z2688,Z2688⟩⟩,⟨⟨Z284,Z3799,(R (R Z7176 u82 82) u92 92),Z284⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5063 u36 36) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2105,(R (R Z5766 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6386 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u12 Z472 12),Z4196,(R (R Z7508 u88 88) u92 92),(R u12 Z472 12)⟩,⟨(R Z1389 u92 92),Z5220,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2326,Z5854,Z2326,Z2326⟩,⟨(R Z3200 u58 58),Z6590,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z716,(R (R Z4580 u36 36) u100 100),(R Z7716 u118 118),Z716⟩,⟨Z1629,Z5457,Z1629,Z1629⟩,⟨(R Z2501 u108 108),(R Z6054 u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3352,(R Z6757 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R (R Z7041 u82 82) u92 92),(R u1 Z92 1)⟩,⟨Z966,Z4845,Z966,Z966⟩,⟨Z1977,Z5706,Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R Z6212 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R (R Z7215 u82 82) u92 92),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z5118 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R (R Z5782 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u122 Z3005 122),(R Z6458 u92 92),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4366,(R (R Z7537 u88 88) u118 118),(R u79 Z555 79)⟩,⟨Z1465,Z5265,Z1465,Z1465⟩,⟨Z2355,Z5955,Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z6631,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R Z7766 u118 118),(R u79 Z742 79)⟩,⟨Z1712,(R Z5477 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6090,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R Z6821 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3699,Z7101,(R Z164 u36 36)⟩,⟨Z983,(R (R Z4861 u36 36) u100 100),Z983,Z983⟩,⟨Z2029,(R Z5724 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6255,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z377,Z3992,(R Z7269 u82 82),Z377⟩,⟨(R Z1208 u22 22),(R (R Z5152 u36 36) u100 100),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u122 Z2179 122),(R Z5799 u102 102),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3051 127),(R (R Z6488 u92 92) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4484,Z7591,(R u79 Z645 79)⟩,⟨Z1510,Z5288,Z1510,Z1510⟩,⟨Z2371,Z5990,Z2371,Z2371⟩,⟨(R u127 Z3260 127),(R Z6668 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4710,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1788 u36 36),Z5587,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6119,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3495,(R Z6884 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R Z6955 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4780,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5619 u102 102),Z1912,Z1912⟩,⟨Z2660,Z6155,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z7134,(R u65 Z239 65)⟩,⟨(R u86 Z1052 86),Z4892,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5754 u36 36) u100 100) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2891,(R Z6362 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z434 65),Z4044,(R Z7424 u92 92),(R u65 Z434 65)⟩,⟨Z1341,Z5180,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5827,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3153 127),Z6560,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,(R (R (R Z4556 u36 36) u100 100) u102 102),(R (R Z7671 u92 92) u118 118),Z696⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6734 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7009,(R u1 Z43 1)⟩,⟨Z940,(R (R Z4828 u36 36) u100 100),Z940,Z940⟩,⟨Z1934,Z5662,Z1934,Z1934⟩,⟨(R Z2696 u100 100),(R Z6191 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z7185 u82 82),(R Z295 u102 102)⟩,⟨Z1130,Z5068,Z1130,Z1130⟩,⟨Z2110,(R (R Z5770 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4216 u36 36) u100 100),(R Z7514 u88 88),(R u90 Z502 90)⟩,⟨Z1399,(R (R Z5237 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨(R u122 Z3209 122),(R Z6595 u118 118),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z720,(R Z4592 u102 102),Z7741,Z720⟩,⟨(R (R Z1654 u88 88) u92 92),Z5462,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2505 u108 108),Z6063,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3372,(R Z6767 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7071,(R u65 Z115 65)⟩,⟨Z971,(R (R Z4849 u36 36) u100 100),Z971,Z971⟩,⟨Z2002,(R (R Z5711 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2767,(R Z6222 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R Z7230 u82 82) u92 92),(R u79 Z344 79)⟩,⟨Z1188,(R Z5129 u102 102),Z1188,Z1188⟩,⟨Z2141,(R (R Z5786 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6463 u92 92),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4428,(R (R Z7544 u88 88) u118 118),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1478,(R (R Z5269 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2359,(R Z5962 u82 82),Z2359,Z2359⟩,⟨(R u127 Z3248 127),Z6642,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4646,Z7778,(R u79 Z746 79)⟩,⟨(R Z1735 u36 36),Z5486,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2534 113),(R Z6095 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,(R (R Z6827 u92 92) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3706,(R Z7111 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z987,(R (R Z4865 u36 36) u100 100),Z987,Z987⟩,⟨Z2034,Z5730,Z2034,Z2034⟩,⟨(R u127 Z2849 127),Z6266,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,Z4004,(R (R Z7276 u82 82) u118 118),Z383⟩,⟨(R Z1259 u26 26),(R (R Z5156 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2184 u108 108),(R Z5803 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3062 127),Z6534,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R Z7637 u92 92),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),Z5299,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2380,Z5996,Z2380,Z2380⟩,⟨(R u63 Z3266 63),(R Z6695 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4724,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1809,Z5595,Z1809,Z1809⟩,⟨(R u49 Z2595 49),Z6126,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,Z6891,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R (R Z6905 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),Z4757,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),Z5604,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),Z6134,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3737,Z7119,Z194⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4874 u102 102),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2045,Z5739,Z2045,Z2045⟩,⟨Z2860,Z6280,Z2860,Z2860⟩⟩,⟨⟨Z397,(R Z4016 u102 102),(R Z7317 u88 88),Z397⟩,⟨(R u90 Z1267 90),(R Z5162 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2230,(R Z5810 u102 102),Z2230,Z2230⟩,⟨(R Z3093 u58 58),Z6540,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z669,(R (R Z4515 u36 36) u100 100),(R Z7646 u92 92),Z669⟩,⟨(R u86 Z1534 86),Z5308,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2390,Z6006,Z2390,Z2390⟩,⟨(R u63 Z3271 63),Z6713,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z6975 u92 92),(R u65 Z30 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4802,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5624 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2672 u36 36),(R Z6162 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z262,Z3767,Z7155,Z262⟩,⟨Z1063,Z4900,Z1063,Z1063⟩,⟨Z2084,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6368 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4156 u102 102),(R Z7494 u88 88),(R u65 Z447 65)⟩,⟨Z1357,Z5192,Z1357,Z1357⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5838,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6575,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,(R (R Z4568 u36 36) u100 100),Z7690,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5448,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z6744,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7018,(R u65 Z65 65)⟩,⟨Z951,Z4836,Z951,Z951⟩,⟨Z1939,(R (R Z5671 u36 36) u100 100),Z1939,Z1939⟩,⟨(R u49 Z2706 49),(R Z6200 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R (R Z7206 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1153,(R (R Z5092 u36 36) u100 100),Z1153,Z1153⟩,⟨Z2122,(R (R Z5775 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u122 Z2994 122),Z6438,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4328,(R Z7523 u88 88),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1411 12),(R (R Z5248 u36 36) u100 100),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2345,Z5871,Z2345,Z2345⟩,⟨(R Z3227 u118 118),Z6616,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4612 u102 102),Z7750,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5467 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z6071,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,(R Z6795 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z7087 u88 88),(R u65 Z127 65)⟩,⟨Z976,Z4854,Z976,Z976⟩,⟨Z2015,(R (R Z5716 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2806,(R Z6238 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z359,Z3882,(R (R (R Z7236 u82 82) u92 92) u118 118),Z359⟩,⟨Z1199,Z5145,Z1199,Z1199⟩,⟨Z2154,(R Z5791 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3019 63),(R Z6472 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4456,(R Z7554 u88 88),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1495,(R (R Z5274 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2364,(R Z5974 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z6659,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4678,(R Z7806 u118 118),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5497,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z6107,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z6846 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R (R Z6915 u82 82) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4765,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2624 113),Z6139,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z7124,(R u65 Z225 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4880,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2052 u36 36),Z5747,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2878,(R Z6288 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R Z403 u88 88),Z4028,(R (R Z7341 u92 92) u118 118),(R Z403 u88 88)⟩,⟨Z1280,Z5167,Z1280,Z1280⟩,⟨(R Z2238 u108 108),(R Z5815 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z6547,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4542,(R Z7653 u92 92),Z689⟩,⟨(R u90 Z1539 90),Z5432,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2397,Z6015,Z2397,Z2397⟩,⟨(R u127 Z3291 127),(R Z6719 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R Z6980 u92 92) u118 118),(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4806,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1927,Z5648,Z1927,Z1927⟩,⟨Z2682,(R Z6172 u82 82),Z2682,Z2682⟩⟩,⟨⟨Z275,Z3793,(R Z7168 u118 118),Z275⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5058,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2096,(R (R Z5763 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u49 Z2926 49),(R Z6375 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z4176,(R (R Z7504 u88 88) u92 92),Z455⟩,⟨Z1366,(R Z5213 u102 102),Z1366,Z1366⟩,⟨Z2317,Z5843,Z2317,Z2317⟩,⟨Z3197,Z6580,Z3197,Z3197⟩⟩,⟨⟨Z712,(R (R Z4577 u36 36) u100 100),(R Z7710 u118 118),Z712⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨Z2494,(R Z6046 u88 88),Z2494,Z2494⟩,⟨Z3325,(R (R Z6752 u82 82) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3649,(R Z7032 u118 118),(R Z87 u82 82)⟩,⟨Z963,Z4841,Z963,Z963⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨(R u113 Z2738 113),(R Z6207 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R (R Z7211 u82 82) u88 88),(R u79 Z328 79)⟩,⟨Z1168,Z5101,Z1168,Z1168⟩,⟨Z2133,(R (R Z5779 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z6454 u92 92),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4360,(R (R Z7529 u88 88) u118 118),(R u15 Z524 15)⟩,⟨Z1447,(R Z5259 u102 102),Z1447,Z1447⟩,⟨Z2351,Z5915,Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z6622 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4626,(R Z7757 u118 118),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5471 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z6080,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z6803 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3691,(R (R Z7093 u88 88) u118 118),Z139⟩,⟨Z980,Z4858,Z980,Z980⟩,⟨Z2025,(R Z5721 u102 102),Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R Z6248 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z372,Z3978,(R Z7254 u82 82),Z372⟩,⟨(R Z1203 u22 22),(R (R Z5149 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u122 Z2170 122),(R Z5796 u102 102),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3045 127),(R Z6483 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4476 u36 36) u100 100),(R Z7567 u92 92),(R u15 Z621 15)⟩,⟨Z1500,(R Z5281 u102 102),Z1500,Z1500⟩,⟨Z2368,(R Z5983 u92 92),Z2368,Z2368⟩,⟨(R u127 Z3257 127),Z6664,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4696,(R Z7828 u118 118),(R u79 Z755 79)⟩,⟨Z1783,Z5506,Z1783,Z1783⟩,⟨(R u49 Z2547 49),(R Z6115 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z6866,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z6949 u88 88),(R u65 Z22 65)⟩,⟨Z811,(R (R Z4774 u36 36) u100 100),Z811,Z811⟩,⟨Z1896,(R (R Z5615 u36 36) u100 100),Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6146,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7130,(R u65 Z233 65)⟩,⟨(R Z1046 u22 22),Z4886,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2076,Z5751,Z2076,Z2076⟩,⟨Z2883,Z6315,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z4038,Z7374,(R u1 Z414 1)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5177,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5824,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3140 63),Z6556,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,Z4550,(R (R Z7665 u92 92) u118 118),Z693⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5439,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨(R u127 Z3295 127),Z6728,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z6998,(R u1 Z40 1)⟩,⟨Z935,Z4811,Z935,Z935⟩,⟨Z1931,Z5659,Z1931,Z1931⟩,⟨Z2691,(R (R Z6186 u82 82) u92 92),Z2691,Z2691⟩⟩,⟨⟨(R u86 Z285 86),Z3800,(R Z7178 u82 82),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5064 u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2107,(R (R Z5767 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6390 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z484 u26 26),Z4208,(R (R Z7509 u88 88) u92 92),(R Z484 u26 26)⟩,⟨(R Z1390 u92 92),Z5221,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2327,Z5855,Z2327,Z2327⟩,⟨Z3201,Z6591,Z3201,Z3201⟩⟩,⟨⟨Z717,(R (R Z4582 u36 36) u100 100),(R Z7730 u118 118),Z717⟩,⟨Z1630,Z5458,Z1630,Z1630⟩,⟨(R Z2502 u108 108),(R Z6055 u92 92),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3355,(R Z6761 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R Z7042 u82 82),(R u1 Z101 1)⟩,⟨Z967,Z4846,Z967,Z967⟩,⟨Z1978,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R Z6218 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R Z7227 u82 82) u92 92),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5120,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6459 u92 92),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4368,(R Z7539 u88 88),(R u79 Z556 79)⟩,⟨Z1469,Z5266,Z1469,Z1469⟩,⟨Z2356,Z5958,Z2356,Z2356⟩,⟨(R u63 Z3242 63),Z6632,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4638,Z7769,(R u79 Z743 79)⟩,⟨Z1730,(R Z5478 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2531 113),Z6091,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z6822 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z173,Z3701,(R Z7107 u92 92),Z173⟩,⟨Z984,(R (R Z4862 u36 36) u100 100),Z984,Z984⟩,⟨Z2030,Z5726,Z2030,Z2030⟩,⟨(R u127 Z2841 127),Z6256,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z378,Z3998,(R (R Z7270 u82 82) u118 118),Z378⟩,⟨Z1235,(R (R Z5153 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2180,(R Z5800 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z6494,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4496,(R Z7633 u92 92),(R u79 Z646 79)⟩,⟨Z1516,Z5295,Z1516,Z1516⟩,⟨Z2375,Z5991,Z2375,Z2375⟩,⟨(R u127 Z3261 127),Z6690,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4712,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R (R Z5588 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),Z6120,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z6887 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z6957 u88 88) u118 118),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4781,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z5620 u102 102),Z1913,Z1913⟩,⟨Z2665,Z6156,Z2665,Z2665⟩⟩,⟨⟨Z244,Z3762,(R Z7135 u118 118),Z244⟩,⟨(R u86 Z1053 86),Z4893,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2080 u102 102),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2902,(R Z6363 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z437 65),Z4046,(R Z7426 u92 92),(R u65 Z437 65)⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨(R u44 Z2254 44),Z5829,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3154 127),(R Z6562 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,(R (R Z4558 u36 36) u100 100),(R Z7674 u92 92),Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5443,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6031,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R Z6736 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7010,(R u1 Z44 1)⟩,⟨Z941,Z4830,Z941,Z941⟩,⟨Z1935,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1935,Z1935⟩,⟨(R Z2697 u100 100),(R Z6194 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z300,Z3827,(R (R Z7186 u82 82) u118 118),Z300⟩,⟨Z1132,Z5069,Z1132,Z1132⟩,⟨Z2112,(R (R Z5771 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4224,(R Z7515 u88 88),(R u90 Z504 90)⟩,⟨(R u12 Z1400 12),Z5243,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2338,Z5859,Z2338,Z2338⟩,⟨(R u122 Z3210 122),(R Z6596 u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z721,(R Z4593 u102 102),Z7742,Z721⟩,⟨(R Z1656 u88 88),Z5463,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2509 49),Z6064,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z6772,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z7082 u88 88),(R u65 Z116 65)⟩,⟨Z972,(R Z4850 u102 102),Z972,Z972⟩,⟨Z2004,(R (R Z5712 u36 36) u100 100),Z2004,Z2004⟩,⟨Z2774,(R Z6223 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R (R Z7231 u82 82) u92 92),(R u79 Z346 79)⟩,⟨Z1189,Z5135,Z1189,Z1189⟩,⟨Z2145,(R (R Z5787 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z6467 u92 92),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z4432 u36 36) u100 100),(R Z7546 u88 88),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1482,(R (R Z5270 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2360,(R Z5963 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z6643,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4648,(R Z7780 u118 118),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z5487,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2535 113),(R Z6102 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z6832,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3725,(R Z7112 u92 92),(R Z190 u100 100)⟩,⟨Z988,(R (R Z4866 u36 36) u100 100),Z988,Z988⟩,⟨Z2038,Z5731,Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z6268,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z386,Z4006,(R (R Z7290 u82 82) u118 118),Z386⟩,⟨(R Z1260 u26 26),(R Z5157 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,(R Z5804 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6535,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4504,(R Z7639 u92 92),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),Z5302,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2381,Z5998,Z2381,Z2381⟩,⟨(R u63 Z3267 63),(R Z6696 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4728,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1810,Z5596,Z1810,Z1810⟩,⟨(R u49 Z2596 49),Z6128,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33246 ok33246)
