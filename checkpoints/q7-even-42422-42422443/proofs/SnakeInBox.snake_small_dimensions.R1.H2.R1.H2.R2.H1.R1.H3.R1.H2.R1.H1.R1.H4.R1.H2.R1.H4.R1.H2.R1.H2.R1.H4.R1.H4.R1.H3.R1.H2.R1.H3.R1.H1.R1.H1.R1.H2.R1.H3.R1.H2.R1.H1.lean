import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s34866 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 1135006070465789976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 131955086458956) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 8117396136133673811988) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 918820091528314908) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 81370840555540) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 8707773020082839044132) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 918841538850160698) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543159) (lf 16643981356) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675210) (lf 1826896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 93465468338218) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345229) (lf 9150287701274697891856) (lf 14832345229) (lf 14832345229)) (node (lf 1441187619047669792) (lf 864793388674187322) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676901) (lf 765688909446594572) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 15838576720) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 1080969471201902616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806795) (lf 14362001492) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323242064) (lf 8117513229723985657876) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7526974222789667537028) (lf 98966985670680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 11677319212) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 1004423674189283364) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554745) (lf 9003074047650059616292) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 119858445107246) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839492372788973043788) (lf 1099000917913403462) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105583) (lf 134152364916786) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 9298077826646756917264) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 7896125303430559924288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032807) (lf 115458116829196) (lf 8121032807) (lf 8121032807)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1171591) (lf 3178857) (lf 1171591) (lf 1171591)) (node (lf 25841409253391) (lf 131948912214040) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 136355548954736) (lf 44535523156041) (lf 44535523156041)) (node (lf 16309182643) (lf 7748398213060121411620) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 138549404860440) (lf 13892968591) (lf 13892968591)) (node (lf 12416622741) (lf 918839882200645676) (lf 12416622741) (lf 12416622741)) (node (lf 66526426882121) (lf 972870984376451114) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599027) (lf 118758396592166) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 13825761358) (lf 12550643867) (lf 12550643867)) (node (lf 16845856939) (lf 7896134304032744914996) (lf 16845856939) (lf 16845856939)) (node (lf 1827035) (lf 1099008066416705644) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 891813888269008952) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797329) (lf 1080949679992307736) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874311) (lf 136352327729216) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 8117540246923703418892) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 1098997064119550032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13422952580) (lf 3178869) (lf 13422952580) (lf 13422952580)) (node (lf 12953444497) (lf 10469343260) (lf 12953444497) (lf 12953444497)) (node (lf 50033618231379) (lf 1004413776973873164) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 8117396144929766834212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 963882476215304236) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 891813887665029176) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025499227619436) (lf 101166478721066) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875768844) (lf 1135024764781297750) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16980025501) (lf 9298023804341949300790) (lf 16980025501) (lf 16980025501)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 13288210502) (lf 3178765) (lf 3178765))) (node (node (lf 3557138469) (lf 136347495268376) (lf 3557138469) (lf 3557138469)) (node (lf 120410282221707) (lf 8855419050058031251528) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824881924623227781164) (lf 738671709728833556) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 100061195714584) (lf 3825524773) (lf 3825524773)) (node (lf 59929625468941) (lf 9298239989218691383372) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 111060607123476) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 6863008549520194945170) (lf 113260167282716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076821) (lf 1004400584444756004) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 1062939679261327396) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 12483584058) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 1135043453861691436) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 14967046232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 972870984980430890) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270351) (lf 810727103401459728) (lf 270351) (lf 270351)) (node (lf 1581241) (lf 113262180548666) (lf 1581241) (lf 1581241)) (node (lf 7449944167) (lf 8707664920497642422284) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 14093713490) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 109956800512024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197556295) (lf 1117012562409111636) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 6272640672762163413028) (lf 1990771) (lf 1990771))) (node (node (lf 918820095555379332) (lf 102265520603160) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11363716797751741530132) (lf 98961684070444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804250415255) (lf 1004403883113906214) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 7969759143044550311974) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330428900450345598996) (lf 112163272949836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105565532897460) (lf 7527091336166825705524) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766813) (lf 1099000918181838922) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 8707836078174203740210) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 117657408552976) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 9150503900445091135552) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121032777) (lf 129751768203276) (lf 8121032777) (lf 8121032777)) (node (lf 3457325) (lf 990902974870585418) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 14630469656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523123217) (lf 105013293342740) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867093) (lf 9002776810074652622884) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512728588) (lf 981891931620196380) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443154597) (lf 1080969471201902636) (lf 16443154597) (lf 16443154597)) (node (lf 48933972287513) (lf 11946156082) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315739) (lf 134151559610406) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 117660831105108) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 117659824472116) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 972878680488017976) (lf 17249050873) (lf 17249050873))) (node (node (lf 12953329821) (lf 98959536521240) (lf 12953329821) (lf 12953329821)) (node (lf 14497161414) (lf 8855355999663247949896) (lf 14497161414) (lf 14497161414)) (node (lf 15772246187) (lf 990868890815528972) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 134148204068944) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 12886327440) (lf 7527082315773431414812) (lf 12886327440) (lf 12886327440)) (node (lf 102158438020456222074355730) (lf 972854491702034444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863540) (lf 108862657576996) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161207443) (lf 963877534721294388) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 1117004865827602476) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357895706) (lf 101161445752888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824900700) (lf 828755796904312874) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361549) (lf 1135026965952036954) (lf 10537361549) (lf 10537361549)) (node (lf 138551351525532) (lf 8855355989767643299894) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 129755660517446) (lf 3293453) (lf 3293453))) (node (node (lf 125355399856260) (lf 11677319192) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509461643) (lf 9298239987019668127816) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104396091621) (lf 747678908983590932) (lf 139104396091621) (lf 139104396091621)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 1335429) (lf 1335429)) (node (lf 162731479318564) (lf 1135007169977434136) (lf 162731479318564) (lf 162731479318564)) (node (lf 130306960629901) (lf 117661569302606) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 120956211920916) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929061901273685835922) (lf 119857237147676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254355) (lf 11006631972) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306077785) (lf 8117540260117842952228) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98966516703364) (lf 918841539252813888) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524816023605) (lf 8043645202929371578414) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 852063) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 101167015591986) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 837748701165731856) (lf 778267) (lf 778267)) (node (lf 614467) (lf 131953878499386) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 828739302619283468) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 14496366680) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3277149) (lf 1155205) (lf 1155205)) (node (lf 8633913991695749628042) (lf 963882476215304216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1117024657037197396) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 7969741127546529169444) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 13086916632) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025331) (lf 100061195714604) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1062972118746890278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 7453313359374526644262) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028833030774806) (lf 1080976071694614604) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1531963) (lf 7527136372163099492404) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 134155384815696) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023647) (lf 12348686392) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 138548129792016) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 12885590080) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 8707754992490189996044) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 9002956974950468698186) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 16912449560) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418129) (lf 1564767) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187077582389332) (lf 7748434241857140441124) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187981) (lf 112155286667299) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 963880277192015916) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1004421476105519154) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 1062940778772955174) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 131954482479188) (lf 1286173) (lf 1286173)) (node (lf 12953542813) (lf 138550545711156) (lf 12953542813) (lf 12953542813)) (node (lf 106994141370981130044981282) (lf 6567779557548658819084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 9002956965054864048184) (lf 17249018049) (lf 17249018049))) (node (node (lf 319523) (lf 109955994976280) (lf 319523) (lf 319523)) (node (lf 99739700883462732043010058) (lf 113263120072776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 9003074034455920082956) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 9003002018643323879512) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 9150422815860589019164) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 1004400583371014164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 118758262374436) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 837769597188259894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 688172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 1004421476508172344) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599021) (lf 115460130095146) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805813397) (lf 16912769148) (lf 10805813397) (lf 10805813397)) (node (lf 516155) (lf 1116992771199762486) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 7969741114352389636108) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 120959835799626) (lf 3490065) (lf 3490065))) (node (node (lf 3691372583) (lf 837768490630152216) (lf 3691372583) (lf 3691372583)) (node (lf 8634058123378647646346) (lf 13690896460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9298240007368016167116) (lf 97866467393556) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1116994970222805016) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 136353267253326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 945837291111841812) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093899) (lf 107212048072720) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864371) (lf 9150666010240467468316) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 122606553006116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 990882084955062308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659603) (lf 963875884313002048) (lf 5838659603) (lf 5838659603)) (node (lf 4362543129) (lf 9150503890549486485550) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556749) (lf 16375513183) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 8707691962986127622194) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 918813494458548240) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 900825484228100160) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9002839847275296391180) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 129757136912476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 13825064984) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 138552827412566) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 6789167521225479897124) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 1335320) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 918836583665713196) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 14966669354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 828753597881057318) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 1135019269370642508) (lf 6107144219) (lf 6107144219)) (node (lf 12550824107) (lf 109963242962996) (lf 12550824107) (lf 12550824107)) (node (lf 1826911) (lf 118760074444888) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 12348883000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 864776894657298456) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8855401031261475225664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 990868890010124300) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 1098993765584617552) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109960827551876) (lf 3457393) (lf 109960827551876) (lf 109960827551876)) (node (lf 131403384971431) (lf 864776894657429532) (lf 131403384971431) (lf 131403384971431)) (node (lf 101553901283135817486237712) (lf 1004392886252634124) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905641320629) (lf 7305739405685070168100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 13086916652) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 1117002666804314156) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 12819300408) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926889558125) (lf 990883184466690086) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980074653) (lf 864791189650931766) (lf 16980074653) (lf 16980074653)) (node (lf 1876163) (lf 738667310071709708) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9002983986652628320312) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 117653515894808) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 13422461000) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630630988) (lf 6789140490831622602772) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408193) (lf 1099008059235991656) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 7600959364060951412764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1004413777510744084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 134151425392676) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 12215148598) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 14362001452) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 13288333382) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 891806191687614506) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832378013) (lf 9663873040) (lf 14832378013) (lf 14832378013)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 93467883945996) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 14093533264) (lf 3293461) (lf 3293461))) (node (node (lf 100617059360903) (lf 927840484519739416) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 117661435084876) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135037413930598604) (lf 7453313349478921994260) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3359055))))) (node (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 864791188308672536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625501773) (lf 136353133035596) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 828743702276407316) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 112160655638556) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1062930883168428052) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 972867685371740196) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 927848738104918074) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 16912449580) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 14093639762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549869) (lf 1062942977796210730) (lf 16980549869) (lf 16980549869))) (node (node (lf 8117288054694580748428) (lf 79170474704912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253865320504) (lf 105565599039546) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547813) (lf 6789203536828359393292) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 16375513168) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 1116998268757737496) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139599) (lf 1080981565829988436) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194349) (lf 972858890352525332) (lf 16175194349) (lf 16175194349))) (node (node (lf 918813498284261508) (lf 107214463729688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 864790088797028396) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 105014367158308) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 6789167522324991524902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297269) (lf 9150666020136072118318) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839352759550854397980) (lf 1004418179181199434) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105567) (lf 990889780731052082) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 113259361976336) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 8043699256020504772672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 118756651761676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 1098987168514834502) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3211625) (lf 1237127) (lf 1237127)) (node (lf 11142112669538808283150) (lf 136347495596056) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434573) (lf 138554572243056) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 7969759141945038684196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 819744752848519196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 105558753935404) (lf 16443187381) (lf 16443187381)) (node (lf 48934106505241) (lf 1004423674591936554) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599019) (lf 120957419880486) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 13826023502) (lf 14698127515) (lf 14698127515)) (node (lf 16845856923) (lf 8043708256622689763380) (lf 16845856923) (lf 16845856923)) (node (lf 1827031) (lf 6051198665889813790732) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7969903268128231079992) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346521) (lf 1116978477548142616) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745223) (lf 138551351017536) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 972854492306014220) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1062970465587003472) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 7084333436405832597532) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222141603906) (lf 76972189941772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461493) (lf 828752498369429540) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 981896874993221676) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626206978123) (lf 909832140437930040) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 7305739408983605051434) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86322065875085) (lf 1135024766928781398) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565599989916) (lf 7527172402059630149686) (lf 105565599989916) (lf 105565599989916)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 118760544075846) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 138546786959384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206375243915) (lf 131954818023496) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104396091627) (lf 8707601874500905631764) (lf 139104396091627) (lf 139104396091627)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 12214255640) (lf 7046750245) (lf 7046750245)) (node (lf 130306960629963) (lf 963883575726997582) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194287) (lf 9932767252) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061901273753084066) (lf 8855364982673246896156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 860288694903832612) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 1098968476817162276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703378) (lf 13087752250) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 14764728412) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 8707836073776157229098) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 98965710602256) (lf 778273) (lf 778273)) (node (lf 1581217) (lf 12482936890) (lf 1581217) (lf 1581217)) (node (lf 7986815079) (lf 101164465455116) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 13422362648) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929465358) (lf 16107044948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 6789149506826970382372) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 105564055535640) (lf 3154255887) (lf 3154255887)) (node (lf 12416622771) (lf 12080021548) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164807) (lf 12819152934) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956054201) (lf 765703203097755686) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573015638421454868) (lf 981896882039767116) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1116998273120780468) (lf 100067638165556) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103053652125) (lf 122609640030288) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 9002983983354093436978) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 119856431841296) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 8043708263219759530048) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 134149814779916) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522861) (lf 111057654382666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 1117012562409111576) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434513) (lf 105015306608690) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 6789203550022498926628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956877) (lf 10940022812) (lf 9731956877) (lf 9731956877)) (node (lf 16443154581) (lf 1116998268757737516) (lf 16443154581) (lf 16443154581)) (node (lf 66526426865689) (lf 14966734898) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315707) (lf 8707773021182350671910) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 119859854393428) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 119858847760436) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 7969660049559096819724) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 101162049732664) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329809) (lf 100059182366744) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8707854071681992327180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 8707836095766389784658) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3375481) (lf 5033271307) (lf 5033271307)) (node (lf 16107700398) (lf 810733700471226396) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 1004392886789505044) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498612) (lf 111061680865316) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 12080930868) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 113255335444524) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825607806998102042) (lf 122607895183416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245805) (lf 8707691958588081111082) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230797) (lf 16107462768) (lf 121506572230797) (lf 121506572230797)) (node (lf 138550948823196) (lf 9150503894947532996662) (lf 138550948823196) (lf 138550948823196)) (node (lf 1990851) (lf 7305658327697637818380) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 134153707094086) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682161262724) (lf 1080959575597105176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478226456770) (lf 8043708269816829296716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507057823949) (lf 6789167512429386874900) (lf 132507057823949) (lf 132507057823949)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 162734700544036) (lf 102260219002904) (lf 162734700544036) (lf 162734700544036)) (node (lf 129757137707210) (lf 9150548944137946316878) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040911023) (lf 9932963860) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136196747268) (lf 3506559) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 14966620196) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 972867686445547556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 105564793733166) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605901) (lf 1826920) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 828760193340211250) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 102264245534736) (lf 188431) (lf 188431)) (node (lf 680003) (lf 136351925076026) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 7969822179145682452492) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 129756868477016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 24741897609229) (lf 13690830872) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 119861129461846) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 8117315080136474017828) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 117658683621400) (lf 9731956871) (lf 9731956871)) (node (lf 12148170917) (lf 12214255660) (lf 12148170917) (lf 12148170917)) (node (lf 8191327264458147414166) (lf 1099000915765919782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 828753596270444582) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573028833030774804) (lf 1080976068271767619) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11584834533905444192282) (lf 105565196386356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1135028616763637916) (lf 972892974609006674) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023615) (lf 115461069619256) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 85764859985944) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 1080969471202066496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 909804095912099852) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 8707836091368343273546) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490069639) (lf 3285391) (lf 13490069639) (lf 13490069639)) (node (lf 16040452263) (lf 1117024657037197336) (lf 16040452263) (lf 16040452263)) (node (lf 62127843385361) (lf 122609103093823) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434528969722038816768052) (lf 7969795170742057713700) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10805715085) (lf 112161125400620) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 981894675969933356) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564376776) (lf 1062972119552196658) (lf 14564376776) (lf 14564376776)) (node (lf 9298289549712696230074) (lf 8117540261217354580006) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 136352529055828) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123835) (lf 102266795671606) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 6789140486433576091660) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 8117540271112959230008) (lf 17248952513) (lf 17248952513))) (node (node (lf 352291) (lf 112155286667288) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 8855365006862502707272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930605) (lf 6125057704176870785044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 1062968266563846232) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 16107700368) (lf 7527136358968959959068) (lf 16107700368) (lf 16107700368)) (node (lf 981902380672499858) (lf 828743701672427540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 120957285662756) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 100066497560630) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 131948912214060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 105015709335608) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599005) (lf 118758665027626) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 8117315066942334484492) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 13556842570) (lf 3522833) (lf 3522833))) (node (node (lf 6912598055) (lf 864790088797028376) (lf 6912598055) (lf 6912598055)) (node (lf 8634058124478159274122) (lf 1080976068271833164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 801722102901522452) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 900825483422728216) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464460) (lf 138552290541646) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 990873288056635412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 9298275991627431346204) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 1004418176631062564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 9003001990056021557284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 981890282822516800) (lf 5838921751) (lf 5838921751)) (node (lf 8120705081) (lf 113261375242286) (lf 8120705081) (lf 8120705081)) (node (lf 51132995575837) (lf 16376389748) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 11946033202) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 112159850332176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 109964048269376) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 134155183489116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 1351139264859291684) (lf 1080977167783411736) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1071978770998050958) (lf 131956025983066) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 93469494558756) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 1597464) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573477) (lf 102260219002924) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 1004411579963850794) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 8707691956389057855526) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 113262784577614) (lf 6107389979) (lf 6107389979)) (node (lf 12550824091) (lf 918833285667848244) (lf 12550824091) (lf 12550824091)) (node (lf 778331) (lf 1099000919121363032) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 129754720993336) (lf 2105473) (lf 2105473))) (node (node (lf 2214830105) (lf 900805692213133336) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 119859653066816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 76972793921548) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 990910671452045392) (lf 3309875) (lf 3309875)))) (node (node (node (lf 109960827551876) (lf 3482023) (lf 109960827551876) (lf 109960827551876)) (node (lf 131403384971407) (lf 900805692213264412) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716465226540220432) (lf 860288693293219852) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 139104664576181) (lf 7453313358275015016484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570207763) (lf 1335340) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1135017065582231596) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776136) (lf 12348809272) (lf 16644776136) (lf 16644776136)) (node (lf 70926889558109) (lf 1062940778773151782) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10478164982626875818004) (lf 14362632278) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953493661) (lf 105565330604086) (lf 12953493661) (lf 12953493661)) (node (lf 1876131) (lf 7748371178268217606156) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 990893080071340088) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 119852807585816) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 1135017065582329928) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016382146554406048989228) (lf 90169885884436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440961))) (node (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 109961632350236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076883) (lf 122605479264276) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 891802893152731172) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074117) (lf 13087719478) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825655861) (lf 1080981565829988396) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 14966898758) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 8707755008982864412714) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537312397) (lf 7084252365015470014480) (lf 10537312397) (lf 10537312397)) (node (lf 1564855) (lf 9150666024534118629430) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 7305676342096147333132) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 14496235600) (lf 3375385) (lf 3375385))) (node (node (lf 127005875364007) (lf 12080021528) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 8855401037858544992332) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399366860) (lf 828743700665794580) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3408207))))) (node (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 900819985864507416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140365) (lf 138552156323916) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194347) (lf 8707691946493453205524) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 8855355975473992138780) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 1062972117538930708) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 990882084149657636) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 107214866645050) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023607) (lf 1117024657037197356) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 14966997074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 7969939289228668715050) (lf 16980549853) (lf 16980549853))) (node (node (lf 270363) (lf 9664036880) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 112162668904506) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134156258156708) (lf 97865930522636) (lf 134156258156708) (lf 134156258156708)) (node (lf 3391773) (lf 118761349382226) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 1135012667535654936) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028331806791) (lf 1117010363385823316) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248952557) (lf 8707836061681529323540) (lf 17248952557) (lf 17248952557))) (node (node (lf 918820095555379338) (lf 100066497314840) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325255864341) (lf 900818886352863276) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 1099000915631702052) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 93469628776486) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429905047) (lf 13423108168) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 7084369478396991160372) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766861) (lf 972888576562495562) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105535) (lf 1098976173398556722) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 9664364560) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 112163071557696) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098345) (lf 120955675049996) (lf 8121098345) (lf 8121098345)) (node (lf 3375405) (lf 9002956972751445442630) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3260777) (lf 1368199) (lf 1368199)) (node (lf 11142328850567594852390) (lf 138546787287064) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523155985) (lf 138555109113976) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 8117333094534983532580) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 963875879145439276) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 1062972119015325738) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599003) (lf 11140923430) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1080977167783411747) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 113261777895476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 909828286778523704) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 1134992876326060056) (lf 4362346513) (lf 4362346513)) (node (lf 57730333810761) (lf 918844280784126024) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846250187) (lf 8707836057283482812428) (lf 16846250187) (lf 16846250187)) (node (lf 3473719) (lf 1098999263142838352) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 16174669969) (lf 95667980976156) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 122604942393356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 8707691955289546227748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 13690830892) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 1004413779926663224) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227553884) (lf 828755795293700138) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361557) (lf 14631067738) (lf 10537361557) (lf 10537361557)) (node (lf 138551351525556) (lf 109963377180726) (lf 138551351525556) (lf 138551351525556)) (node (lf 1990891) (lf 6272640659568023879692) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 120959567364166) (lf 3244301) (lf 3244301))) (node (node (lf 98967120789636) (lf 810743593928343576) (lf 98967120789636) (lf 98967120789636)) (node (lf 129207314800843) (lf 136352864600136) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873101) (lf 91269397528596) (lf 132507057873101) (lf 132507057873101)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 1138821) (lf 1138821)) (node (lf 7046897703) (lf 1080963973643681816) (lf 7046897703) (lf 7046897703)) (node (lf 121509793849485) (lf 13825114190) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 115458653700116) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 10469670940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 1004403882979688484) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 7969939285930133831716) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 1116994973108994106) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 7084387489496965791790) (lf 4362543157) (lf 4362543157)) (node (lf 51133398294605) (lf 14967079004) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056887) (lf 1062942977796407338) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 819734302656217104) (lf 221207) (lf 221207)) (node (lf 2105537) (lf 117660227125306) (lf 2105537) (lf 2105537)) (node (lf 7047274567) (lf 7305739392490930634764) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 134154512400466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 1117002666804314136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644899552838074382) (lf 16643981396) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 91270471270436) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 107215269134360) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740197) (lf 864791188308672556) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 11140849702) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 8707628905994274553894) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107210772) (lf 13691543628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136352328261814) (lf 8855256909476329340980) (lf 136352328261814) (lf 136352328261814)) (node (lf 138553297944780) (lf 122610311200848) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056383) (lf 108863999754296) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 131951059927056) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 113262583201856) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 7969885229540465754124) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 1062960569982255178) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 16107044888) (lf 11745452175) (lf 11745452175)) (node (lf 62127843418185) (lf 105015709261880) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528305913909) (lf 97867541135396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187983) (lf 13087506460) (lf 1187983) (lf 1187983)) (node (lf 134702322458773) (lf 918844280247222316) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426767385) (lf 1004413779524010034) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250203) (lf 972868784883367974) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 1335380) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 131953475846196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 8707529812508821061644) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 1062950674377605176) (lf 17249050817) (lf 17249050817))) (node (node (lf 105563922071696) (lf 102258474057752) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033081294923) (lf 9298077857433082495048) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 1062926485121990668) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 990910672257384536) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 98966515908636) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 1004393986301149204) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 11006509092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161240211) (lf 13087703092) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 13825065004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 1004418177973239864) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 9002839863767970807850) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832345243) (lf 16107724912) (lf 14832345243) (lf 14832345243)) (node (lf 138551351476380) (lf 113261912113206) (lf 138551351476380) (lf 138551351476380)) (node (lf 1990819) (lf 7453232280287582666764) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 13556645962) (lf 3408145) (lf 3408145))) (node (node (lf 1026919682161262724) (lf 1116988373152940056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8043708269824413548682) (lf 113263388508236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091597) (lf 8707628896098669903892) (lf 139104396091597) (lf 139104396091597)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 162734700691494) (lf 12482723864) (lf 162734700691494) (lf 162734700691494)) (node (lf 120960038027404) (lf 119860592590926) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040714415) (lf 129752305074196) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017453136398098436) (lf 3539327) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638579237) (lf 136349911810076) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1004413778584485924) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528305946681) (lf 8707836070477622345764) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 105564055699520) (lf 3691192343) (lf 3691192343)) (node (lf 8120639541) (lf 7527172397661583638574) (lf 8120639541) (lf 8120639541)) (node (lf 51133398229021) (lf 15838576735) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 7969822200036403380274) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 105562780467216) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 138550948364346) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 828739304229896204) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 134154915053656) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 59926403964965) (lf 1080976068271767576) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 131955757547606) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 8707610890496253411364) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 117660831105048) (lf 11745239183) (lf 11745239183)) (node (lf 12148170901) (lf 1080963973643681836) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571222) (lf 1004403883382341674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 7969822193439333613606) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 1080976073842098252) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 8855301945472603127860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135028616763637916) (lf 1062972121699680338) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958111) (lf 118759604551736) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 810733698323546136) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 1116998268757901376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 7969903243938975268876) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 1062960569982451786) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13490069637) (lf 3375473) (lf 13490069637) (lf 13490069637)) (node (lf 16040452239) (lf 1135043453861691416) (lf 16040452239) (lf 16040452239)) (node (lf 12396716465226540220488) (lf 120959097626716) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 112434676543674628493180980) (lf 8707664933691781955620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1319057) (lf 112155286855724) (lf 1319057) (lf 1319057)) (node (lf 65424633258023) (lf 13422362668) (lf 65424633258023) (lf 65424633258023)) (node (lf 16644776150) (lf 1099000916571226162) (lf 16644776150) (lf 16644776150)) (node (lf 2072701) (lf 972868785957175334) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 138551552344148) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550840477) (lf 7379562420672666271798) (lf 12550840477) (lf 12550840477)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (node (lf 1157563659344281792) (lf 972878681561825336) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 417827) (lf 113254932512792) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 963880277192114248) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722466349) (lf 6272631656766815633428) (lf 62129722466349) (lf 62129722466349)) (node (lf 3350935) (lf 9003074076237361938520) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 9932890132) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 11006705700) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074131) (lf 107214598209590) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 136347495596076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 101162049855544) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719085) (lf 11409358890) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805813389) (lf 1135043458626453624) (lf 10805813389) (lf 10805813389)) (node (lf 516143) (lf 119858981978166) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 747674510937079820) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 129755928952906) (lf 3178773) (lf 3178773))) (node (node (lf 3691307015) (lf 900818886352863256) (lf 3691307015) (lf 3691307015)) (node (lf 1679437) (lf 1117004865827668044) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 7969795161945964691476) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3260747)))) (node (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 918839882200645656) (lf 58827026571307) (lf 58827026571307)) (node (lf 129757137707148) (lf 9150666037728258162766) (lf 129757137707148) (lf 129757137707148)) (node (lf 70926084153425) (lf 81370840432660) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 112710479093893) (lf 13087408144) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412517) (lf 864786790262095916) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 972882533879054372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445145505848) (lf 1062939679261524004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 11677630510) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 972886377539240006) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 115460666966066) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 8855355968876922372112) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 9150485886046581620800) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 111060070252556) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326245) (lf 15838576744) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 1351139264859291660) (lf 1117005965339246616) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1071978770998018190) (lf 136354072559706) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 7305676355290286866468) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 136350381572120) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573461) (lf 12482723884) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882133) (lf 1004413778987139114) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 11140726822) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 963883580894396494) (lf 10537361555) (lf 10537361555)) (node (lf 16845856947) (lf 112162266251316) (lf 16845856947) (lf 16845856947)) (node (lf 778327) (lf 1062970465587028060) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 134152767569976) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 918820090991050776) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 8855419045659984740416) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1062926485121794060) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 118754235842640) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13422870660) (lf 3506545) (lf 13422870660) (lf 13422870660)) (node (lf 131403384938639) (lf 918820090991181852) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540187664) (lf 9396019212) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 139104933028069) (lf 828752496758816804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 1597484) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 927853678659469356) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 14966784056) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 97867943788586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875817996) (lf 14362894422) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980123829) (lf 8855301946572114755638) (lf 16980123829) (lf 16980123829)) (node (lf 1925351) (lf 7969732107153134878732) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 9003002001051137835064) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 360472) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 117661166649416) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824881924623630434348) (lf 738671708118220820) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3473729))) (node (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 8855337961075482624028) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610195) (lf 972858889748545556) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 8707755005684329529380) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 1116992774085738550) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 14630469676) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855771) (lf 13556768842) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050861) (lf 8707773023381373927466) (lf 17249050861) (lf 17249050861))) (node (node (lf 121506572181645) (lf 702640712344371216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 9298276005921082507318) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 765688907835981836) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 14764703824) (lf 3408153) (lf 3408153))) (node (node (lf 127005338427527) (lf 1080962874132037656) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625469003) (lf 9150548943038434689100) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 7748461254658811691028) (lf 1957999) (lf 1957999)) (lf 3178833))))) (node (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 918834384642424856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 9150666036628746534988) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602945163411) (lf 9150503880653881835548) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672078421) (lf 1099000914557960212) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 90166933454884) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 981891933633462330) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655833) (lf 1135039055815114796) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029609626) (lf 14496292952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484317) (lf 8117540263416377835562) (lf 16980484317) (lf 16980484317))) (node (node (lf 270359) (lf 1116971880478507024) (lf 270359) (lf 270359)) (node (lf 1441222253865320480) (lf 9150503897146556252218) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 7969795157547918180364) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 120960372670546) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361715851) (lf 918844280247222296) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523106831) (lf 14630469716) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663541484) (lf 9002983966861419020308) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 918820095354028164) (lf 107214597963800) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 918833285130780716) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1004396186532397094) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283577) (lf 7305676356389798494246) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 13423370312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184565) (lf 7379517383576880857140) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733389981) (lf 1062972121162809418) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056439) (lf 972875383026942002) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1134986279256752144) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 8855355995265201438784) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584161865) (lf 9396092940) (lf 7584161865) (lf 7584161865)) (node (lf 3391789) (lf 972888576092667978) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 11142328850567594852366) (lf 14362001432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434569) (lf 9298276037806919712880) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306159701) (lf 765702103586127908) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1224996691971784716) (lf 107212853379100) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12148056213) (lf 12885426220) (lf 12148056213) (lf 12148056213)) (node (lf 66526426865737) (lf 1004403883919212594) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 129753513033766) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1135020368882270286) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 12080283700) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 6789068428839538032652) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 8707773031077955321912) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 95660598984728) (lf 10805813393) (lf 10805813393)) (node (lf 14564270279) (lf 112163608428616) (lf 14564270279) (lf 14564270279)) (node (lf 16846250155) (lf 9002983962463372509196) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 129749620686928) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (node (lf 16174817425) (lf 9150368772665060474908) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 1004418175020449804) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513076) (lf 9002839860469435924516) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 107214463991860) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 1080976068271767596) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 105015709139000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675347548) (lf 7969822195638356869162) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572230805) (lf 14631329882) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671697354908) (lf 112162400469046) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1925315) (lf 6789149493632830849036) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 13288407110) (lf 3260685) (lf 3260685))) (node (node (lf 125356406513826) (lf 837765192095219736) (lf 125356406513826) (lf 125356406513826)) (node (lf 120410416439435) (lf 138551887888456) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639757) (lf 747678907372978196) (lf 139104127639757) (lf 139104127639757)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 7046897701) (lf 1116992771199516696) (lf 7046897701) (lf 7046897701)) (node (lf 130305886871693) (lf 1117005965339295822) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 118757188632596) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 117658213859356) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 12819136548) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 8707809048879858073636) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 810733704834072708) (lf 1135014320964337722) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542169) (lf 7896071250339426730030) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 1564776) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 9003074050948594499626) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 100065222246416) (lf 221199) (lf 221199)) (node (lf 581699) (lf 119859250413626) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 7453313345080875483148) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 120960775323736) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 112155823800344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 16912449620) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 747687703466000420) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 112163272884248) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 918834384642424876) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 14966636582) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 101166210285606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573028832560988180) (lf 13691805772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136352328261812) (lf 9150404814656219037748) (lf 136352328261812) (lf 136352328261812)) (node (lf 121510666272924) (lf 6980100176) (lf 121510666272924) (lf 121510666272924)) (node (lf 2023663) (lf 111063023042616) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 136349106503696) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 981890277923520576) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 891789699013197836) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 1098989367538090058) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 16643981336) (lf 16040452267) (lf 16040452267)) (node (lf 44535388905489) (lf 1826879) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 801730898994544676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 109956800512044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495457864) (lf 972875382422962226) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846250171) (lf 91266445082662) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 1597524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953542837) (lf 136351522422836) (lf 12953542837) (lf 12953542837)) (node (lf 876611) (lf 6125057699778824273932) (lf 876611) (lf 876611)) (node (lf 17249018097) (lf 1098979471933440056) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 105557411594264) (lf 303139) (lf 303139)) (node (lf 99740291233317385855918146) (lf 927851480038883400) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478765) (lf 1098955282677825548) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440955) (lf 8707854113463434182744) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660560) (lf 7084369465202851627036) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 1004396185324437524) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748852) (lf 115459727441956) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161436819) (lf 1135014320561684532) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 117653516222508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 972882535221231672) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 11409162282) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 16644595832) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 12214501430) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 747674509326467084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 118760812511306) (lf 3457297) (lf 3457297))) (node (node (lf 1368103) (lf 819754091852234776) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 963882476215369804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 6789203541226405904404) (lf 139104127590605) (lf 139104127590605)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 162734700691492) (lf 1080966172666970136) (lf 162734700691492) (lf 162734700691492)) (node (lf 129756131049612) (lf 131955220676686) (lf 129756131049612) (lf 129756131049612)) (node (lf 8855513644349823500462) (lf 134150351650836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787531) (lf 1335363) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 138548935098396) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 90166329475108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 9002983975657512042532) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 107215269298240) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 112161863598126) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 15839518828) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 828760194950823986) (lf 974943) (lf 974943))) (node (node (lf 516111) (lf 109960827043856) (lf 516111) (lf 516111)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 14764802140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1117004865827602456) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 136353804124246) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 6567806592340562624548) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 119857706909720) (lf 13892722831) (lf 13892722831)) (node (lf 16443154611) (lf 1116992771199516716) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061472918) (lf 11409285162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410180837560) (lf 8117396146029278461990) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3959660571) (lf 1117004870861127756) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 9150449850652492824628) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553297830044) (lf 1099000918718709842) (lf 138553297830044) (lf 138553297830044)) (node (lf 1958079) (lf 120958627840056) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 837755296490422296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 117660629778496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 972854491232206860) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 990907372917112912) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9664774276) (lf 3408241) (lf 9664774276) (lf 9664774276)) (node (lf 96218744414351) (lf 810733698323677212) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 1004384090159480844) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104933028083) (lf 101166076067876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 112163272884268) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1080973869248479276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 12348547128) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727732084829) (lf 8707836071577133973542) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 981902377450422358) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980074677) (lf 7527136373262611120182) (lf 16980074677) (lf 16980074677)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8707836081472738623544) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 5637505048) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 981894675970031688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792233005) (lf 6567779561946705330196) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375425) (lf 1098999263142936668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 7527172387765978988572) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 14966489108) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 129753378816036) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 963870386754863158) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 138546787287084) (lf 1515577) (lf 1515577)) (node (lf 138003542139035) (lf 1099000916973879352) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 129753781469226) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 702640708586242064) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 8707610877302113878028) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 134153975529546) (lf 3277077) (lf 3277077))) (node (node (lf 6912663591) (lf 918833285130780696) (lf 6912663591) (lf 6912663591)) (node (lf 51132727140427) (lf 8043744298613848326220) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399416012) (lf 101165002326036) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293515)))) (node (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 12885426200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 981902372551442516) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242088) (lf 1098959680724140052) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 89620666875928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 918829986595848236) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 1004421475165995044) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 1098968476817358884) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 1116988373153251374) (lf 8120639513) (lf 8120639513)) (node (lf 68725718491165) (lf 1062972120894373958) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 129754318340146) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 9150503874056812068880) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 918839882737614912) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584161895) (lf 9395896332) (lf 7584161895) (lf 7584161895)) (node (lf 3424553) (lf 16375513192) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 688152) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 138553095848026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 765702101975515172) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 136352529055768) (lf 13892706439) (lf 13892706439)) (node (lf 12416622757) (lf 900825483422728236) (lf 12416622757) (lf 12416622757)) (node (lf 48934106603545) (lf 122606955659306) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255135803) (lf 115459861659686) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 981897981551394894) (lf 10537361547) (lf 10537361547)) (node (lf 12550758555) (lf 927840484922605620) (lf 12550758555) (lf 12550758555)) (node (lf 778319) (lf 129749620686943) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 7969885253729721565240) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 10469212184) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852103) (lf 131954281152576) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 7969939272735994298380) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 1062968266563715152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13422952582) (lf 3539313) (lf 13422952582) (lf 13422952582)) (node (lf 8781505959233624260750) (lf 85767544471580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 14966423564) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104933028021) (lf 7969822192339821985828) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659219) (lf 107214061338670) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 112155823800364) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 891817741928415288) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 8707664936990316838954) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164980977407000588) (lf 1117010366271782998) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980123805) (lf 9150449851752004452406) (lf 16980123805) (lf 16980123805)) (node (lf 1990887) (lf 738667311682322444) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1062950674377801784) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 131948911886360) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 119860189937736) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824868412175078228012) (lf 7969732111551181389844) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506497))) (node (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 7600977378459460927516) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369429) (lf 1004421474092253204) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 909817291662245924) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 864793393975787578) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 16107044908) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407790235) (lf 14966931530) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050845) (lf 990885382684540970) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832345237) (lf 85771570872336) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 7969759128750899150860) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 852048) (lf 3424537) (lf 3424537))) (node (node (lf 819750800901554310) (lf 1116991671687872536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688525) (lf 119860458373196) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 7969822183543728963604) (lf 7584211023) (lf 7584211023)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p34866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151421c44378a8a10da21ec54508790bbe1bd82ee85e70dec17942f586f60bd2238c39908e10d361bc834c840b0764102420183b20802103c1d9040d08be0ed822e9fdb01dc7f6428983ba0a22146c1dd051911e61cc847888e70e6423941ff83b207fa1dcc395077112e62a184b8896f150c25b44b58a8612d2176c37b05d90bc61bd82f085230774148428b83ba0a2a147c1dd051d08c60ed823087770e541dd43b7872a0eda1d9c39507650ed61ca83b487df0e5c1f743f1872e0fc223bc39908ed12c62a184b08967150c2594fef8c123fba284c5410a1114162a085048a07150428145078a82141a7f3c3971fcd42f61ca90bca197160481b50898732422283cc1db20f107ae2c181ea90eb150c43a502b83ba40aa807c37b201d43260bf810a8eff21c43bf42038b36080a3c8c791033542d685a8ec88f3f21c43cf4819906a20623e1c8710f85431e80282789d7f3afc76450c5849a01dc11647798ef2219a861c5990d5d43062f185e90add42fe0a5811084bb1ce412e81b6a17b01442cd83baa17702f405c8026a173004c2ac81e8a16f158400d9042a103420423e848b1c1942067c284851c1d2d565aa831921012d5650d830716a911d61cc8474a16b3b042458de49d7f3afc2428de4a167075c01a908b0aa607a2858c4851f0d42be2428f88a15b052c05881b68f0704dc29e90ab08c2209c414888b11021e0c40a815b030e12623c6c7e30f1942ae09d86bf08c2139a854ce6f1bb6120c73950a7899612f45234bbd8c0e18142b7486f90e221ba501c31f06120c6c50148ad863e0c6c4564bb997662ee42308bbca14b0114851c03300ad428670b8f9508fe3e3284cc71f0e4e1c2223ac64108e92d7e5af909888eb03bc23a509f8e9640bc843856e9243248418c88bea13b0e5c2e4856ea13700d4022805696bf0c641838b5ea133283c1808a22a12f039423b50958026006c02b5093a10e422a848c0330212423e00b8056a11b150c26a508b808a0812844c5410a8611c2843c5990b2a1ce213cc1d504f142161cc80e508e940be3a5902ea1070e6423a5081940a0c0450d507f8b0207a283ec03300b941ee179812100b93dae7b58f77083e3e0a83cc5c900fe08ba4f7c9ef04412cde309860f0add08860e9806904412cbe2668bdc964b13142618be487fb36946d483fd1b3927fe20283fb1ee127be3d0876085ff0bfc4f789ff164a0c7459749ff86060c2c59b49ef85fe27fc4f7830513e541de393871d0d6941d639f86e2a0e70de43198637069941c61ff8f98a0df074c036822083db075c0f6477990661de20f6c03903d941b62bf87030ccd41ae3828668a0d3160431350678aba157c36950658aaa155c3694ff18b363fc2831c0ff02b5418639687290e4e07ec17a81ad04bd07f6396872903fa097a82fc60106ea02ac12342cd8e820e120f5c1d7059a07aa82ec7a10f29416e82287490e7141661ca85450a860eea03cc25f00f203041f7505780da087a3dbc8790f6d415682a85d30baa301282acae50ba22c0a0f5c03b03d5414e2b786570be141460778478a09f0e5402580c10775080e0ec805104a6080a826c2d91fe10a1e0138ff5050e0bc2825c07507d941260a1813f07d9411e2a185fb004e04f40db47ad91161eb23c2c8810f09411636186c10add02a62e08616814b029400680a8a0870764101504180ea0fba7f8c1d91fe140fe7c08f6d207b10046cf443b8a8a030421d503b80ea0fc281ccf810812367a81bc03903d140d61b981f10c0209240c982d6a0671afc09d8334a0630de4367902f8c0a1ce2816c54106f21b4439c502b8c8203bc14650298c6215bc33d866aa033154480c85dea04f0c641838b56a04b01ec2b185610aba08c40a28026a047034402b502181c600dc0bd81068d6f1b1c39c46b38d6e1c7c359501f909a1e6280ec81311161dea80dc5512033212443c8836a02f073c016823903c5405601880d1014505be2da82370bb5058e04f816302de06da426c8691099404e0ba80cf013d40462ad85550459403e344812505e11fbe3f788790f2905f60be8108a01b121406d8100a01315f415381e290eb1a2409284b48eef214c3bb45e18f0220d443a41118d8a1412085c111001e042a030c073013d017e030800b00bd17761cb90088a8f17842a385dca017038408350098b9201fc1f7500780e6092c11640e181c2037c0db50058f6e21e4430443b8c2a10ea801c04f004d3fa60ee82bd1fd140062a2843a8fdb20cc3f647e590f21fba3abc7570fc91e8643c87a0821f007408748438fce1fc2407c389065d07960eb81e48eb71d6c40747598eb2210a0f2c2c703c91ee63ad87b88fcf1d643f34fff8fe621a440647a38ebe1e8a7fec7ef10f221227fdc5811f393fe60eb81e48fef038c087475f8ebe1fda0f4c1d703d13fde0eb81ec8edf216c3b745fb823e048c01345f78bf615542fb4ff5824204740134ff38d8a050c2824ff180a208127f7c54107b210ea0cbc197031e1af419b86e50cdf1f2c445887c870f0dbc1c346698cde155c33442ff9fde3fc418b82ff14053fc67f78b5f05fa288a7f7c31105f20c3c5074fed83b2095c1144feb9e6a11ec7994fe981c618dc1464fe7827e050c1f84fe59e5e100479d4fe3888e2fb27f0c44f0882268a7efc44d08862f427eec049009a06da7edc037021d) (ReplayFast.packedGroup 6 0x175c6004b2f898a132c6104b25964a293c51584c1148d2c965928b2f186d46a609284b8a34f19cc34d51a58aba08ba8d1c3fd10f63dc28d0c0ed01d206da8cfc0e1233b00cc08449af935e111460c519b8e821aec2899118a3330de40a081b6a27702fc304913aa32f050c1ef8506a28f08b43069146a32b31044d7844b1831464e30a80c10879437605d90dca323086c87d42b98572448a8c7c17101c1463609381b6a3170cdc8c38386a3130cdc8c3c7cd0fb1461603991838b7e08b23d2c6bf02761f2c19b470f843608f43d287a90f5a1f74123870f070d46064d78c4108a2300a8bfc6370cd5418e09c851120c544b641d912ca2fb00c404f5171a2e2051c14446678afe199a8b8d02b22e20a2a8bdc55703d945e62e3822ea2ef063419b517581ee06ec0ad51738d761b9254aca950a3e300a8b8c63f0a0945be08e82eca2db049425b47c98f9222320cbc21b032d45ae1cc83970a05456e10d905f22b60cda8b4c3e10296141a8b3c3d922c1459608d867720a5458e0a381b6a2c31c74390850722bf069c800515d8f1a05728adc7cd0f5d43f609b86bd21fa05728acc78d0dc5455e01b809e89cf04e42735155834e141a8a9c0b70c120e9421e515181c204328a7c03320ae009a8a6d05700ad452e3bf91498fb60e128a3c5c9200145162cb83b8a1c31b1487051438bda189a8a0c033021944fe2aa85650cd544f62c181e6a2770ea421e5139874a0f220acc0f902b113a63ea84e8a26f0e1c0ae878b0fbd44d631d868a827b04f409f8026a267045409851318c6a4212897c1b705ca097a3fdc8290ff544b642a8620a257177c3b58850a2271d0488951298d021ce2215c3cd0c0610aa893c63b0e7144963018246a24700ec7fb47978eb21e5a890c72f04bd447e09b86bd066d44762df822aa2371d0488cc387222f1b9488ac8650fb1444e0e28089219d444641e88170935443e0a190e0a21b1d6442550ff8e8e43fa885c6bf079a13a2884c3850f0204c2883cff505e544163688508a20703e409651018236126a867c387219e032287fd0d5215a18823c8c7850f2143f6372878d8f1a221a6bec2391af943ee09d86bf066d35fe6bf82391e1543e609d84e8a1ef0e9c2b750f5808a410a879c185066d43c608b8130a1df1d041c3477d8efa04aa876c58103cd43ae0a18506a1d3166c1dc50e78272145c872c6bb09d1438e3ea8884a1c30f6428350df8af608e480b901f0bbd43761ee8080a1b70f6421d50ab90aa1eb43e590ab048d065e35e86e5032e21f43d68246a1b305343688506a1af03e40ad50d5837e434e3a38386a1a3182c31350cf8ee21f7a866c13702b942b63f0885e8efb1e143be47818f021f7a855c18f066d42863018248a13f219444450938136060a83dc41d082e0f64298507180ee01fc80050578082010c0db400980121e3a829c19b107d1dce06486210ee6217a81ec609087940e6018809f205f005402b50138ba6378a804c1f11c55401e304862696bf0e9425b4a03806a3fe2490c0ef0c820a3a456c1d9213d09761be825c8f0714443c14163806e058a143c37b050d22562bf905291270dec83d489183b2424a03cc39700f1223e84090a0911740e47be48818a8242b243fc53b215521ee200907090f31b0c8174871915a2482434ca0316bd0b361b782cc90b716dc82b4835805e4022419c3f9207920ae01890128fc7076c803424786ea091a10fc1d3043d0f5e1c883d6873f0e3c1cf42d786e60b5a124c3750491090e1ba824287a70e441e9424586ea09120f1c1cf03c509ee0ea827a870b0dbc1c2438386de0e0a1c0c36f070111961c9846487430e3c1d043a3871e0e8a231c39308c511a61c9846889d314ec274442b8a7e10aa3f0c7e30fc11f263f187c88f6b1f8c3da47ab8fc61eaa3b9c7e30ee5066e41a819a8f1720d43c547d5906a20aa3b8c8350ee11e0641a87808f3b1f543ce476b8faa1daa3dec7d50f7900264198008904720cc4114805906620123b4c8330ed12046419881090b3216c42c47b390b61eca3d4c85b0f51205e438881690cb220443f4829910220a23e6c8810f991efe44087be8f4f22043d3483b911620ea3aec88b0eb9209e44588269027222c40947f991161fe23e5c88b0f951f0644587c090a7214c432483190a620c2410c853104120be434882e900321a440047f390d21fca3b2c8690ec9207643d881c8fff21ec3ff483790f220da404c87910111c6e448871a911b225438d4889911a1c6a41fc8930e3520f6447871a9077222438d45519076154241cc8390aa120de41b85508f2720fc2a8478f907a15420cdc79303351d763c7819a80131d7400450c5883a0fc2199c37106650cd61b88334866f0dc419b44eb8a7613aa273c53b09cd125e29e8496893314f424c449d8a7a127224dc53d093510b629f842c9fc711347f143d187220f421eac39107a90f3e1c883ce88cf0e4c23350bf83b6431284ec541217d04462a08110a1170764845509783b64272837c399212d41362cd904c83fb16dc83740bd817a07f2824c3972091412e1cb904aa0a31904828503b872e40ea80bc57b202d40ce1b89032a0830e5c8204ff38a523fca12fc37d04bd079e0eb81e6887f151421f422983b608a2116c1db045908ae0ed822a8a03150428043f3872e0fca1f6c39707d90fae1cb83ea8873)) (q (ReplayFast.packedGroup 6 0x4be600392e118ed4b062a0879b0f321da496052f78066423c08652f3992a4bcc97ac17f0582042a979cd13041e3392978c03b18ed4b0642680930bbe05449604d1f9a3e42f465841e5a54a079468b52e182fe150496141e598ee08e4649803b8076079296ac02d0052079464952a598ee4a940034c29805a30a2959c38905820db2952c5412549444617881fe985300a483f8c9297d716fc1174853871209ca36dc03504e60d6c7fc46d78c363002328c08515d9001e0038c768b17162c349869119e1162e69d869719ed001e68692e1000e30a22c4c41f17d904662a185452565001e95480830a8633fc68283ff09be001c346811909b10f562a185450b1e163415cccaf217a33ea08cccff0a8215141e38cfb082a340420f8bea800f346c9548d051a2615d41ff806b189e12ec29c92d51996001c64981cf023216dc65c820b041e32bc66e804505b2092c0ff41198902137c3158575072248d43fa875f10a61d6c3c7865108c6119c2c4858b0b1a1b5c36d81192221001e03583ff0aea4b54665848109be18ac1c88c4f0a720f542318467000e046415c92350fea1d7c429878f0ca216242c5858d0dae1b6c88842b98b660ae468b43d5901a1fcc1ea85b3253a345a96ac48109be18ac96a880d10121fcc43083d50ca616cc14e8d1725df4a7464952ed83ce4bae1058c92985334349708d130e461cc43568cff1a36342434884871852137c974d2a91a0930a62a08c28a5cf00cc972c04500b932ce2a18545196642f469042b98b020ae2970cd0d19fe4b7c97052e38a8214445ff52e187fe4aac2a08d0509be2ffa96fc08308294b762df85f2a5b7150457e52d98aee4b5e01681e2a5ab137c92a52d38eb216aa15ec63701c60af414752d188164a6a2c8c40d209500fe01f859107451de6315877920194b3e38486dd185d41662a1854108e6422400b855f20b14b362aa822ea457154c91552cb859619b2964c5410a8a4b1e03f85c907e54b1631b828ea5871c1429852c18daa14c295fc015013d4a8e36a92a2a22b44543705123834606ac89181ed03054af619c8364a577150c2a092a6a5730ce41b147798ef2195295bc2c30e114ad64df8a490a2e2942892c0af22494ace1e39294a5631d1c1c152afa22a1b8a956c4c516914aa62a1854125514aae31a9088a553039423952a787324142952c707254705fc29852a18b020afc0f3529f806a41fa891c58122454a762c082c722454a6e2a08545253316f41f552978a821c1c2965295808e0ed2949c1170e8a0c7488451198e821aec88c50e980a243a2948c74f0d691ade3a586b6a51f4684841528d866208ba91ac06b07fe48d2945c23910694a262b2822ea50f0ce483c528590121dd23ddc8110f754a0e3a792818d5a49fe3978626a037406c933527d8e0e49da93dc691099d49e63628500a4ef16fc2fc52758b7e17d2939c24b230549c62af8204a4df16f41f7526d845a49ae2ae9042a4d317241f85267880e186c2ed526580d61004048526389b649743a78738a4c314b40a18536a4bf050c284525d89b619f4269520b8b66186c905525b853a37ca8d4c06b0b6646a28e8c5b5046e08828d4c40107a545fe34491a89a1f011c1dd4c8f857a45fa0fbc4ed20dd07d61bc8377058647420e8cc8f1956082c687400983a207d40fb8008a4b30b0c354906aa26f06fc3a29136a4af06fc89b525581ba18bc2335253a40620fa928c57f0cd9493e3f08876a3f710348fd524d84f61ef43c9524b8e8a492634d88770fc20e12923c7450709491627683eca487039408452418aaa48fe2b28664a47b003c00e80a2a47716d42ed52398aae15942fc417d806e05f291bc6930ca548d626f83d4a03f407c2ed484390860f4a919c635210548c606280a0a45f1fb43c7522d86160c74556522b8aba17e28ffc22b23fe08a2914c17f06d132ae8e68caaa44f0d8405352258c3217da911c57f0cca15942f852218aa615742fa521f8bc204b290ec30116e1486e2de9040a43315fc3808664a42f1a4c5a752158016005c086521380d20242908c37906fa483e2e4807f0461483640c883ea4170fe42ed52098b6a20da902d20517f1481e2db83d2a40b300c2628a32a3eb15d414f91f4a40714fc057819aa3eb18b48fa52019fc22f442228996a3ff157400a8206a3fb011c02e439f8b1a0e7a8fdc4ed207547e624f91f7808e0ee28fac6910916194a8f9c62704d529661b08a58a3e318d433251ef81de190414851ed8b7a17c28f5c765012147a62c181e8a3cf034413451e5845608a42aa800d03d1478e5658309155947865658303156d477e1bc837d2239477631b828a83db16040f651db80d2024a3b2c7650f314766354832aa3af0de41bb8364a10b127c84244658c5e037423251d581ca04328e9c62d0ca547463818364a39f160c7fb51cd86f60df48e5c04503fd47261b886bd1075471e3e087d6a38b1d1c867c1c5219d22363f0888ca3872f8c5e8844b132d449e23784b88c7f18fc89351c18d7a1b928dfcdfb1e9e0a9c72e51bd834a142287bd001087a0f9487b5003836e468480151bb829a1b4428251b9816202cc01351b7826e1af419a51b58d0e0bd28d9c67702360b5a88fc21b223d1f3e3e187cea3633fd4013827f05e146ae8d5905515fd46be28b8511185d46b618581150cea0b5a8d5d0551886) (q (ReplayFast.packedGroup 6 0x7740ed930d86ca4c2e1b6930982820d32983c1d703b238b23bcc4850ef1087e03485b5043d4c1627683f0a6070f7405d8438a387011c1e3907ca2db1a248b644498892470a980c1430a094bfe39787290c862ef297cc6c925f14bf602783b4a5f706940cf8182a5f3050c23585270a09112697c844908a6305a97cc9a3088e26b2979c5c107e54bc62938476a5df164c1db52d5809606da7f0cfe1133611245f652d3a5a626b4226899aa5a7114c2278c00a58304340c1525ba4b60a6c1538f24a4b7496c70f4cf39956082c1048cf2a55b18fc14752a58a8a02dc0db528d838604b245ac1d9072a166c82248b3916622d42b74977837e07140e18976a4e320bc4064c378a7a30da710c4610a223882932ca4f097e30da905c60d0add482631b8664a3b701f427a83f080e701cc11751d18e421ca4384519b8e921ab28b1c54122c513a628986bb22e6466c442818509d144461828303149d1de601782a70ef14146316827899430a9c14f8c8898df31bc65082b907360f2462b92e7195d31be2a88ca1057231bc1cd83c917b132868118ca120a23372650c20f1925316662c81571941431e14981e6a0d743d42ae822aa0bb15fc2df9020a0a31aa4407c2c3101d33b630c88529967036431690c723e9216e0e7883520ba216a3dcc68d20d515462a892ab19da341423f8d09197632ca2a8cced0aee073c15c838f07aa150c2a08545195e346c15384851a0a0e6482884732112332c06b801d002e157c314856507e633fc84582d1208609e43dc8551049616dc65c4ceda222474464991db0a8615046578d1b1a0a122c23990891a12003c00b855f0aae33b47fb51db8362150c3988541195e34141cc905108e64224178801724e1474688892ab2046326a888c4851926346c811c2c92279408638185f2a03708e49054d4182f6455a15cc5430a8a0ae269ac5a90ca534b601a81e8906f1edc0ea883704f616b494642c5858a44f268fc03101a2016a676c2050646135215dc5830576079a675c2d919a70e241944cc598ae001c62f82af2041330e039822c99771aa48464cb582f6042a658c20b195d31b695689fa98af4bc40038d1318ae31ac1058c6d19530114653c0312045321616c828a98f715042a2807507e531be1e18d088bbf001c62f41d383a615cc904459fa29604b2299cd2709be34d20f5c2bf1ff1025601c91e881270374317924c800f15042a28007012602542de83f3001a4bbc0f54221803a003408441eba0fe31aa04acc7701260254649410f8a2e309a04acd131a2e001c04a810f2552341431592e11a35043e9548573259232e41ea8d0503a608dc2da83932036340204acd130ae64b2495481eb197234141ea8d0d1a36074c11b85b50726102436e862b2031024e0038d130b3e024c04a8c850442043c9548d348443150c2a2858f0b1a347a087c5410a8a073c2bb92c924ca043c11085ad07d60fcc00e800d07ea00b41058cb1214a03146769212821f01a49649265005a15042a287610f2a4b641058293196200cc85280c5242602341fa8151021e0fb2110c3930f4220dc110862f0c560cc466982bd1a81025604a80072592167c9328d130e6a1c8c63d861b0c4e2bfa04ac093000e167c04a85410a8a0fb400e800d2592499468987350e46189c29984071a0114ce2da802d0aee1504653879b0f321da442691db24ce177c0a886d50a6631ba653c5b5005a15dc80b8293194e213c3b491db02a2041a04ac0930b6a001c964859f24ca00b4689857707ea02540a891db0ed62144653d2671a0102561fa80930b6a001c964859f24ca00b46898577012a476c3b0876b0ed21e84428879b23a2499c2ef901706621b54107829319d60e241b34095800e167c04a809298df16d4034802d0aee34b46538849109e1e843b4821f18de484a653c5b50a82177c28b851d184d31be11f80c5041e33ac1c48270812b0fd42da8069259249940168d130aee025496092a4812b0fd42da92c924ca15dc63792670bbe02546964c6f8b6a01a439581b10e461cc442488510f421e748e8821f202e0cc411f820f04160a4c1b1836b07121c2465482bd008a444204ac5410a2e2bf2049c0072592167c63792c924ca33146898ca7012a32d466180930e6a1c8c3138cbf0c3632ec2a388510f3a4a9680b92a38526042a65dc5410a2e30ea65acd132592083c97a8cb4812b15041fa84090a5e330a049c02d0aee4b242a08545012a1e6c3cc8769109a024c03183f30b5a32ea04ad017041e0a4c65a8389012932ee9648cba994f4b24653820f196932ee9338cbe994f0544964817f05820e246618409012b00b42bb85430a8a082c6538033217a01149738057065e32ec1de80c50d1a163404a8cbf0ec6186c9695265847208cc662459f800e4b242cf82331971167e6808541000e15142de83f3003a018c006929b1a2631dc2cf8ced8ed21e6c96c82930219167e1fa802d012602440a8859f15fe17b49598cb3841e33722cfc5450723112c57641e581ba09ea01fc41f007d001e97c800718ee4a940f28d1725e24bcc20085b300d60e4496a8d130ae64aa496092fb202e083c10582930b3e32cc93292f519d932ce2b98d311966482c20f88490fca46a2932c1cf0c564a8a2cfc4010b6615cc2cf85db109e1da493280c525ed4a8e2b985412546406297dd2f11925) (ReplayFast.packedGroup 6 0x3e4181821b1bd544465b2911117c950f67ef8be2a84f070c45c53e1937e509c3a283869377070c0df89baa6db2e6c9b68bbea78b1ca439793c4898f4f845158a3f098e293a597cb2f147d50dea1b84d4a8771d1c310543996ee0c0c5265437a70e14baa1ac21b048909263d68248a8671d1c30f54318e421cbca17c65f0d5d50b632f86b0a8571d1c30f9249a15a434a888c7450d1a19d48889248a32327a44ee8a4923222852a14c2331d21509e4df90d31881125e3398496a84b168c30f49bf838606fc4df46e58d7a04dc372478d8e520514a04834c8dcb1e343725423a8120a428d1cc411832111c5f2487b9bfe397c14d8f1487fb0ff48d1887b08123dd2a10c281201d507e490917ea1af147486b540d8e8a50329d5c50d275550762228c16a34f493c8d3497b838606ec4bd541b9e961a447a754199e923f043498fbca82f16e42f85415a812009aa09c0ef08ed50460188058a7c34f8426684cb17b1079631681e4a70f1ca43979386a81f28ac51c84411465503639e8bc2a81728ac2238a3896d32e9c5b4811526b1502639b873501ce4da2a03c7470709501626d8f34952b2a546225403988229342628c34a803164c1dd43738a7a0dca9ffc63705194ff605b8438a7f71d145df53458e8a4d12793cf271d254fe617f8f34a7ef45b459253f58b260eca3dfc7bf0fb11fee3fd8a32a72748b49c953f3943e06ec53a4fdb977e2eb42218ba481c7038c7ed53f18b820fba9f7c07100de06da9f6c0eb06760a229f5c5c304594fa603d81b685930b2438453e785660d329f2c46b09714f8e4df80ff13f54f8661684c917c94f7e5d68ba508822e6a9eec12527360bd29edc60527b30d5c11553d789962ec27e8c6931fa14f560ed81dd12364d3447f53cb863a4f2a9e4c745063a4f229e9c31d09964ee29e8c6bb171d4f3e1cc91bb12d14f362e1822aa79703e428d812ca79303e4288812c9f5b110c1e68faca78f010c09351038376440a9e2c65b0c854f0e3978125278245fc1ca8b3703b2077417a53c18c1e184c397839927362cdc0ec82f4a77f343c1e453bd85024ed29d7c73d0c924eba9ddc55f0aca185a9d5c53f262a1afc9d5412d837604b41c2459f83861d1408a859ea77303e40e1851d059a04b63ed87df0efe1e2c09653b7861e2d3a8e8c52b0bda4742456c7370e521cd43978bbd115a076c0ee93b2a76b0bc4177812120854ece9d982f4a7232c049c88af08127075404953b3834a0d329d8c5b90be506360ec81dd05dd04b60c6812ca75f472435e93ad90fa1b8a9d5c82911114ea62dc85f4a417184490553a78e7a192434d53a58026008405353a38e6e1cd49d0c0e102114e7e0a6836895b34e7c56c89e109922bd29cfd39f099a132c567539f93a2131c4eb539d806e0422916c399072a12c28f0d22d23c14e6e0ee83990c8215ba46ec8db11ba15ba9ccc28105e14e5e14f8e52a72b295c4e489b393ae03fc4d953938bf612da9c8c4cb13b94e3e32486e2a71b07c475f5373896e4dcc258538b80ee08b29c4d0830a111fee5e384cd180510ae98a87fb08554e1e28481a509711e363c6815aa70b045c884464f8c9e2d3a84fd09f22e54e0e0928880a7032b54576844115c94dfe9bf831d062227229bfc9cf062e2a8a1b9c6bd06e54df629490eaa43f487c34d537b867208aa9bcc01d002e030a52fc27d201d126609282f48237046c24c478381f21e0a52bd37914be295a9bcc0f701f22aa29bbc3250d5d496e92d8e8b1bba0a7c7275375869e0a4416747c986a60d74147437386e619dc3e491b2a03b40740985373823e11da9b8c5070a02051c841528d8f024a3224dc673093521b6432886ca6df0384093536d888e2eb29b5c74122114da607581b6a6cf111c5764fe59fca362a9b2c14d028a11da2f0c1310bc21a6a9b1c12505e54d8600b8058a6634cc45804f279c460a6c793533f81d64cfa9afc1bf0599058609c915d22e5057e19c82ce8267057c0c28160825f04cc0c3812e831b06340ad535d8a1214c29adc33906d14d663a29108a6af01341025109838644228e3c071238d4d5649082f4a6a7010c25c5351a64639da9a7c2bf1405223635d888c979b174c2ea8bcc90bf149438447ab8f56217a9a1d34318814d360a6834ca6970144821534985861aa41975347811635828d6c745038646b29a2c1c3070a493c34e5343949a132c6155341809e129c1dc533f86760a3a99ec22d2677003400a805ca6731aa42c25337808a010c17a52bf80164afa99ace8b0532393a999c33900e54cc62628af8a38f05a404f51ada35a471c1c2532f860a272a996c33f045d0e761ce849aa65706040525329803a027a993d1a108f1297e07e8a5ea64b1034820425984b2185a991c4071aa94c86073828ca63f00c4051531d808e0eda98dd079082d4c6606c9050a62f005411644e98e8213a2049c39301254a4e955928ea4cf170486242878ad60a1a91bc575246d406e2bd901a8983130494952658ae6499a448d1cd112101e61be8078a14f429c932528b81a245f2810c57f204132ce14f8cb28d6f0de435b41cf839e4a2a52cc35d14b1480e1ba9202885702bc21553158276442a10fc237043d4b8e28d92e2a24f1a0489351978a4e465a870c52521c1443e293910e906b073c41a5313816e40f27f9c5411fe54c461e08e68a61f)))) (q (q (ReplayFast.packedGroup 6 0x35f69ac89dc8b2b0b0c00d891701aa033406882bf27e62a2c30593d90582014c53b82670c121ca4397836106ae0aac6de84d1064646343218d7d0b2a149420b8397214e4bca6bec6070c0a299446e45958e521cbc32186070c0a237430586091c7e3c2c8578d7d0b2a4fc4853c01f25fd38fe8578bf09b7b006c3058a7704ce523a6becd792881245e311801a8b2b236449d89171162237c4948905118e070c057808b0e1d006ea35801a85630d74853401b85860d7413582b106ba16544dd8eeb28ba0344309860f057e1cbc00d8e3e94cb35f45328dbd04663a2271fc35d27e6517ca3b8d5d1c7e3dea9f2c017029e415a00dc59526760354158801b27ca017200dc35706c22a2c39b87350036006400b905728c613c40a753e58b2a134c15882bf27e60344309860f06ae0d84545872f0022004ca31856f09464f9494784169daf3f4c74a820b1dad1656397859528be51741588a8b057e0bdc1b0835d28c203447759498a9532cbc76654a79f8e3b441058e88a9331cbca2f850b2931529622189409af335e411c82371c7535e66bc82351aa952665978d5d0259085610a879f0fb551562e083ea926b24d411b82391c8d24d6a2a82351b0124c649a8931166d3c3674e8f0d1b9951066d483fb1ee9165615885950cbe0aac19184d1064e0afc9f982c1151609ac05a87290e421cd4448805301aa52648c6c7370e6a4684a2084f123195266394872f0c8642bc4a79498a8b7007c59b45958b2a516a785c4071e15528629784d527e2009c23694368b2b1cbc13082ab28ba1652096c9dd15fe2984563812d15e151de1968b2527bb4f7443a4f619ec20f0c7bf42b186ba0ac27dec01100320172158d47706c20d7415849bb808e4bba158c72f05623ef4a2f832d0b9a0bdc15f82ab266e4bbc8b68b251376517476691a3290716a47c849bb937e17f45f189bb1736468c856c5a521593ef61ae94829d9b3a0c766820b1f79520e158872f0e065284a4154a3890e3e0aa50c2b128ba014c397832328c209ac30a94010791527e2d28c2c85634a7c1584fe39fc61104600549d80664e8a220cfe30882305a158c35d056209aaa4dc1310f020e02a4bc593085e4c7253bc04528f10ac61ab82b126760d8438380d10c26185498e8a77082a4bcc269949709464a3aa4bc7290e5e12e40d2850494ef0ac430a82c106c21c1c068945d14ed4f1628a8c26a51f02d439b873501aa46840db8a7f80fa13ec0a74a779d863c2c9e18de502ae29fc53b42b186ba0ac2331c4851b410ac6029872f251e197c19682b10cc651e2947d29f01aa033402a805301a209aca2e8707251d42be75f92491bca082c857528f86c20aac160948f09a23b0ca4b85ef082a0e5c94793c5292a52664a68b36a51f1cdc394873528824a3c8d091690ada009aa4bd3a90aae4a3ca4a8f0b278637940ab84051501525675f90a92927082ca48ce13215f42bc7cf548f85561cbc2ca4de59bb637941058e12a78739b475e820b1efd3c2e6b48d550416369a761cec31ce6082c7cb485b8466216a053c075081e029a331c6630cb64f0c26a4d5d9aba3c2a9b3d3671afd29e653c832ca8fb0c6c5274f0397622b1c50f8b13170603e410d8dd51bda08e46a24a7d97622b1c5d28a1f16262e0c04580f904363512124c24914e929966be8f0284930e045448a650fae02bc1244a798e5e51f253bca7914fa110c53b50ada15a501aa46cb5b060e287a158c2b10b2904b63a3812c8b2b0cb424c84d484b3165412c53679c7208dc6a94e3f95aa4d9c57f4d7d9c7e08d46be4e3f9ab208dc71f548b959e275c2618aeea9132b041808aae825b03e40964eeb849e09aa6bfce651b2e08cc7754d5d9afe390c11b8d5c906720cc2038d9c9e173c2c6e282331d29521e20383f91b6950ce08482cea15b42b4a19543ba876434aa42d43109b5429e397946109ad13060e184c0937717f44dd8be2965f429c597543ba15a50eaa41d19b0659481e0369206a13b4274937528f8e6e1cd49475481865a51fe09284d4a8fb0aac17a547b8aee15ec7ce54798b2a410aa3bc61504d551d62ca8253208551ce2568508a8e33cf42428f32a56f0cb495b54238e5e51841679363284551be25c84d4a49339bc6ed84851cf126ee5cd874713764922a36cbdd097e28aaa35c61528b551a6331865b177950f6a1e8bc6a8cf2494a32c92d089a25aaa31c2ab057e4f142c28b36a8c30cb41558498a8bf197c8cd545d84a6516e1ae826aa8b32d8c5e2938d1629515e853894ca8ab357c30d8d589e1b08cc78653d98b864f626bfc2351afd2cbe5978c2ca85b1c84397942ca8a710bc054541583ba5052a09c6412825514638282cea25700ac2da823700d244ac048544f9dc208d472b519187021f6c3eb877f0f9604c48c853e589a64f9429753f38cc6161295bd423059d26fe4df93f285931ca439082c895171ca439092b6950b2efc5d2844d173529fe542844d088e29fa542ca8508822a2a5c3cbbf14ea2b1c0458b86a65f1d1c2ea9249a49218828f0d1e1265e2782a26cf5f289708e47314b6996d228d2a24cf3107823cb2a22d4451805511e3e887b322494f5e5e093d7143d5116519944389962fc29e5c745180230ac52693cb1525510639b8735287f46842394b878baa36f22cfc0f90b3d2a1e5fa8a37150e2dac5c38ae91632) (ReplayFast.packedGroup 6 0x1d2c30485450c720bfc39c528f8c124c4c2f680b72002178c1d2801f07e23fcc2b6802321050bfe989928f06f61ccc1bb929f078e0d84381919b06560bfc95bccf319154a3e304924d8e96189a91fc4ad009e0ee2913c67d096d47162de83f2a32f165c39c51919fe61b148988708a31b076412f518ba0f2097a890d12105e9012e02583b4a25f07141c350e3a1c621fa895d2af070d21b643686e0a24f3e5c2418f88a1a715fc91f85f2a15b0e5c2b385590be6104a853c63508e140fe2a9855d0be5400e22591c49fcb08bc12f405b808e016a0b0c1bd010a05827a5c5c507d53c763948f0b8e3a189a123c12522da21d46be93548313086c3a386011e16091c0c4818f23153c2e3d787ad0f9a1f5c19b818521a531be6378d129e07036c06c8f1c926b0e5449a4eeb86320c045054ed5a8923ce23bcc57d0ef109662e1825892f707044bd4eb78e864fea759c683273138fe362937c9aff1a249b14d7d8b364d2a620c11f224d2e1e366919696d70e548014b6983aa49325abc37d225d29be0239352803704b40688a6f06ba006c99d841d082e1494531ca8725e5006e096933b01a2006c531942d14de0d7454393f110660ac42638f34950f1854304826a94fb0c645604a7994fa29e45d44a7d86020c6c5b54a7986122d5a537ca63003604b41ae862328ba50c494f872f14de21a49b18b2514b929be94f9431098e3ad2531c12d0036521252eca5d041e08347184a5d9d26082476a4a5986320c6c52148d7863228fa438d33113b904b600d943106ba235c43480530e5e04b4159947505dd04b600d943106ba235c4348871025a29e4029872f27e629649b1900f10ea0494a3c828127812966397818d07924fcc2c98d0f0c2a4ef490549358b2615ba46bca790036015406280d1126a22bc36a82c703d215c42aa83571e76235c127822a926b29e400d80d1115e014c36a829328ea24c449a824f27b124d679c85731e62186c49a85d90b6a38e41058ea2926b21443ce944f1b164b5c72b49319cca3aec1058f5e825b29e400d943100a60d743979475025a21a4438818d05de0a0415993f3215a2ef41354911856220ce81f859f90665102158c59f05622ea22cfc31b063e2872124cf4b1d66082c72e412d94f2034400d88af00aa1b54062812d058e07a42b883570492105c83c88d71e750b2679d8f390c363cc2124ca7900aa04b41ab83610036014c06880d528ea1cbc15982ef21720b1c16481d7115e0f1ca18835d0b3e092246bcd8b1dc244ac6fb48af9e763cc42038d8a8b3f182c304859e8cb708dc772459fa79a12ec39b852f294222040898ba5150e4d64519424980360d7413586151dd629e402a812d03d20d842aa82c900a6034406a94750e5e0acc17790b903ae03341e384bb28621cdc1248fe51e724fc41f5888102263cec49a85d50c362c046be8b86849312ec39b8b6904924fc41f58881174a044c3a391091465092629794a1286e13c4040412d81a229e409682490e0a1072124c12d0cb629e49f9805301a251d425d801b28620d74124836111ae3f9430593db115e167a46bc609072e4fc400f94688b3f24dc2cf48af8e5e22bc177424984d63bac1248fe51262244446b88d3166d092630a839728b64fc2096ca7927e6014c06880d528ea03341e384bb003650c402a835d0e521c842fe872f06c21c241ab93a328a204b430286070c12182c9ed939b14b214944df84d526c612e408991911e06092453181f114dd2966096860500361c843948a790e12015406680d506c24e8ca2893f30c0e4e6c30593db0c1250240ee835700a60344a3a83c7097650c41ae8737115e4adc2b5802714ba0fac44081131c7e31045808d7d14fa2962620cd7f1e16299252ec72f01020694a3748af8c0e18140ee872f115e0a047f28397177904b600d87210e5229e438483610a16034425d835d1dd604b457f8937a89e35fa096c911025924d662093cb177d24464888a648b3f2ba452e89d315822abc2cf8ade922335fc30d8934915f063417782f30502044c2b788af126e4d644884b6996d2301a6dec3f91e5d29e6311801b28621c0c53c80d1253e1734029801b06ba0d5c38383611d6e17bca2e80cd01aa09ac30a90a7215a3ad44df85fd07925004256949d26864f5c4478dbca15b1cbc4348871031a0bbc1408b36a14f1854029872f082a0f2494784b528013ad672f8eb504163d5275bc01b06ba0d841ab8a79253e015402987370e6a1cbc9d4855728ba033406a826b07921854a00936327424ada719cd911dca08cc72e4dbda93e50aa53cc01b06ba517406a80cd253e17343838a78951708341078e3294f30d844df8357078e12ec2fe872f09aa52749b182cf284621a432084b9022652545d893e10fb61dfc0988a41215a290a48bceb71eb6082c73042b1863228da00dc72f056229e4a2f836100351656007801700b9006e2ca933b122e2a2c00d860909a636f429292f3082d36f62ca933b003618249f88fbd122e0afc5458607263a14bc9c3839908d64fcc5de4a798b2a4cec48b835706c22a2c39b87350062033c853805d0a4a4f92158c0d10036182c48b93d9057e165453b826705ee1cbc1588a7928c2044c5928dbca14f00c499d92268b2b006c2ca89170c164f6415f8a7704ce0bdc39780d128be29e4a308113165e36f66ae8b01158e)) (q (ReplayFast.packedGroup 6 0xfec67e853f0f2a1e6c3ab880510460e7c22e81f719f2022468383c715a92b761fa80d126550f462318d1927f616046488d11201a14fc29e870707a2527c62e841126562b845668add22a617daa4fc7070a7e51743ca879b0fca201422a8619285a17dc2058cfca8bb1c1c41a945c90a718ac29d853d1012467c234848501ba31d4664817f056a042a1e8c7070b023244688900d0a7e0f4467e840b0bee186422a87fd1012214c62e8233196e01fc939820b1959214e2aa949e87a31c1c2c08c911a2240342aa853f0a76214ca1683cf07a231742db8063082232dc116932b04ca17da429c53f0fe21ffc22b8455018a1864429545d98ea083c0bf945c90a7083c4298cdaa7f7118c68c900d0a7e34549fd94a10ffa1154842c61b1a2102860c0919f0142121484254a18aaa1f94404943119fa527e8fd80db1a054fee68a84631a3240342ab853f27f6105c68885850c361154401882103ee341c8068d110a7e345430d84550ffa1d5c1cf8cf9293b00d402383c700b952160628035078e016a9fdcd151a32403429f93fb08ae1ff43f2943119fa200c410875708c6155c688839f19f207dc68383c7178d07de29e8691099e122c23e8c7503ee340a9fdcd151a32403429f80c51a22161430d803508aa1ff43ab839f27f633e2a24c00d00ad118e2318d10a10b00dc63a44639a16346423183f5080a0fdc62e8cfd181701d480a482589021234681908518e9118e685900d0aae14fc29d853d289234542c08c9108c6341c3488487099e206c412881f0fca1e74400882f08ae115429085230c321b540a885f718163174042815725b231d4151945da566336a605c53f0a76103c67e83d100c64a2a231c557201a342ca248d150aaa14fc29d853d1816340c315848108c6202c40687e70ffe1fcc417839f08aa14842918cf90c321b542fb922518ba103ca50945d19f948960ab92849817155c8068d0b28923454a4f94ab244a155c80694491a2a14fc29e85eb290a0e7c67c849f181611c2a42d00d0aae512468a94af18ba14ec3f588310a46055ca4e8c74a44b14fc29d9485093e33e41cf87eb0fd220c4400852108aa1b5491254af881e2fc2a55d49f201a33f4a558c5d082a50b4a4287f1093e52b63f3839f19f152ae67e949f0aae403468594491a2a160464885550a7e14eca508cb700da33b41e880c50fe21ffc22b54a180e64364a344ced8a7e14ec03683d10fe21ffc107845519da336aa4fc557201a342ca248d150aaa14fc29d848d18ea41bc8428cf9073e1fa440087f308aa1864a4e8cfd21b250b41e88c5d00da01cc65b549d8aae41bc0728c510ab6156429c84fb293a0f84019914f02e2490aa4ec0e50066450492183610bed5266207948f80ea028aa24c53f0c3649c422a8d030ffa200c3ab8831073e512467c848d090e31d48428d0698170f6460554858a7a2fbaa3bc033248551be38385f6a8d7102c2fb542d8a7e14eca1654698a76309aa24c53b2891467e29d853d0c56118a806c3bd00be0ef468883c119f20f14683855323ee127c681931d008e4d042b880b7201a03540238c51077a14e4a158c9128d212148cf8c74a8d318ac29d853d08c620244308d359a6a4a168e18c749a6b0a9c69a500d8c5631442ad85590a7614e429e8151038e06dc09e8029006600d463a8c91090a0a9c2319285201951761e785b7196d05f60629410819f00c481d843100ea13d40db80cf0141036e315853b0a7a11a406b80db02fa31d2938c53b0a7a18ac240945d24e2118aa31c5950211517629d86dd09021482826ccc9209a32b2a2dc075004d514683e8c74a8931b7429054419012206a037c06f00ea4002a18c53f0a7616cc1e7439f8a7e14f41cf542d80d60f42a15c03500b9508e22d80c500b550260728026a7f7011c02b42798c5e09e2838c60920e2460a9f9c44b168948069008bc6a7cb4f349079000a7c3195c32e920aa7b70dec33f8738a7b307842e98e64a4d301fc93453cb80a24f2a7eec67d0d5d37c67ee820692eb25d4153829d1be14f2e2cd83b6a7831a1425b5179868245e24bacddb053e39324a9c63f0515193e327895512ea1934477464f8c9e254c32588e68c9f192432746398c7a18e439c53bd8d021ce431e84b8a753120473753a38cde0cda8d3c6330c621ce2850c1c50e8a469c1c24cf1837a02140ae4b438d76143c36f40af815e42825a0c5430a8215145a08b4308c22cfa677ccf119de06da9d0c7850fb20e029ccc67b0cf215ba9bec74f218219e432b86aea6c717fc2258620a6ab19cc262869ca6a719f49a5c3a516be06b421e449b822e131424d53438c2a462c21d47818f02501a998c70d07094b5e36286c10e4e13448cd865d26e60eac822528f87121aba83fc7490e1133661d2919285ff1d2c3049143016e0344989804705fe1824800874b0c4e178c7f3907d193b071c383818285ff18243a5862726260e9c1d2913b072a182405b90010a8a1d2c0e385ed0bc617a413382ff09764a3c2b79045193a1ce41bd8d39065a21a466c4d398cae466a64ecfe70e6618e434181b71fe6049c00e83f085ff4c4c1ca83a70bd24a3c82285e30ade1d2c30481c70bda02dc8008fe7074a44ec2a282ff1fe60fc4006801d20fe0f1c64e81b70e721a0c0934c9d995632741058d3885ff4c4c1ca83a70bd24a3c82285e30ade) (q (ReplayFast.packedGroup 6 0x28401c8d1900b2186c2ba853d1a16100c93886dd1a06176424f8cfd0ca6157c412881b17f1028602c861b0a7e02840538d0b19f2100c1cf880b08a9028605080a7878233e2050ccf900b2186c9828d190aea14fc1c7858d073e1fac3f487570fce1d6c400884108aa11742d583f5080e03140538d0319fa317403a80a0814f15d467e8c5d09da47eca0994690b5a332432381d5107100e668c80590c3615d401c80a719f216341cf87ed108e16ac3488d06814f0f041e28d1c8073346401c853d1a0e340c1e2869108fa219c26740399a32016430d85750a7e341c1e28691260a00e422a8803100a208442385ab0b1e176c245848719fa342c63a8cad03ee13b486480e51fe24bd4a1084728073016430d8d07078a4c1468c86910aea036c201840719fa342c62e84ed23f615940fb906f1042207463a884510c6122c41a85ab23ea32442a58cc900723ff47fb82ad19b5018629d853d081a13b45fb40599a2a029c68c80590a8e104468583cf078233e422b8061078233e469a923688af1204030c0611a050f3e053854708220164685840f19fa0fd468c853f0a76148422b85ad0aca0f3c41294ad0fe1115e05380590a8e34642088d0b0a421204681848d18ea03941fa840f19fa036c29f8c0b196e0f5c3f887e70ffe207c22b845519f2031430c8825093e17cc31e84731c7e45a48ab4521814e0fd42a38059081e104406d8d190a46342c67e853f0a76302c65b83d70fea1fc441887ff0a41148e2088d0b081e33f41fa853f0a7616b42b285bb0b7e0f3c65b87f50fe21d6c41887e70ffe467c291881f08ae340c0a88cf9018a127c2388ced22d2324401c809e8a8f016405383f51a32151c4178c5d19fa50b43f887e7103e33e41e3804700c2340c2429450905f029c2a3805907ea346462e8cfd285a1fd43f8875b0fce467c681806119f2207e1e0839e8a8f346405380590a8e102c2de83f501b63174685882f103e33e2417c53f0a760f041cf87eb0fd220c44008520903f102c68583f50a76206c681919f101a20bc912852290370f1c29d853d093e4a541ec8c1e8a8f102c68584811a06123463a80e522824a7c648820f0582336a030c3c7293d01660538d1900c2016420591851a0e121c685405987ea14fc20a8d07078a317467e942d0fea1fc441087e70ffe176c1cf8457091611f467c80c518ea340c019804724860164293904c80c30fd4208840f1a0e0f14685848700c200e401b8c91106a31d2030c53f078a176c67e8d0b1036207c3f28801105e0f5c22b8547196e031403051859a0e029c20585bd07ea346406d853f0a760f142ed8d0b103e2004417852188aa148430c86d50be5302e29f853b00e6330c86c843b182901860a8806090cf51048cf48118b7a15ba405c8010fd11fbe31187388f3b20444334653878e47e2053d2851a2a194c0538c5d18a2036c68c853b0a7214f43f787fd10061d5c3f2880910620e7c67c83950f3a32440eb880b07f6101467e8d0b0b7a17d42fc86230c4a1bbc39c8597265615ba405d42d19fa16f42fc86d50a764a743838c751a161234290479d8fde1ff43ab839f19f20e544018831100e1e7462880db1a3214ec29c880b046632dc0ed85bf24ea49dc93e86230c4a1b543788d0b0e7210142cb85210ade120431c8d028fdf4a7c64891850fde036c605532b8c5218fc31c8cc91a0603742344c0b981632dc1eb823319fa2b942de84050bf21c1c6854c0b8a7e302a8c2c0db1a3214fc4058233196e302e93a927d0c32342c202845490172b94a2e84051a15029e06d880b0bea17e405391850c12302c71f904d086d461629f853b208238fc60a40a78c3214fc05280c508ba1ff43f28265230a32dc1eb8cfd0062029a1ebc53f0a7601b42db83d6901714fc29d85ad0b7a16fc67e8cb700da0f5c3f887e70ffe0e7c67c880b21970344052480ba09a33f471f880aa09b14fc29d853d18660e9460a480b8a7e17dc30c845508ba0fdc062932b1a15194e68a92850ca6202c8658c5c9017036c29d8ad517be2f1c1fd808b080a33f453d8d0b0b7a14a42fc46539a324a1468a8c910ca6341c41a880b18e920d624585db103620743ab8863073e083c8fa8cf919b6082c82646539a32194c681880b18ea20d43ca8757073e527c67c4835906a082c02f933b195a03449398c5d046632da405c20b25ce32b2329cd190a7614f4315865318ea470c67c839f0fd61d6c23480d701ba45041078cc9055e336a329c62b0aea14fc24282a7233e202c40487ff10c2194c2d2805f018a1172942cd19077a0f041e28d1519f2341c94f8c91293e340c69a84852509527e24f84d2a7f700d48fe5237a53e32427fec2a5246d34d68cf880910c218ac2ba8d348bb316cca188ffd0bb14c1629f83f9286249ee22a92318ffe1fc28a9c53f0a7a304461b900d8c122b763a7862690a71d3c33e86ac9047005c08445478a76151a2edc53d24f5151e243852288c705fc64143d18a7e186c203823908aa201c3ff88050f3a212c42390170bb6151c2a4864b0b55036e6888d1908c60f444118d15080e31742aa83f919fa47ec68183f500ea036c0c0880b0ffe403429f861b0b0a117401c923090474034688858119222b7462e83fb19fa0fd42ab85550a7e1c1c2fb861910465174044823308ba32dc3fe807f260a214c68148238c32) (ReplayFast.packedGroup 6 0x1c443978729086a10cc25b84b9073218d40ad84d1028e029c5e38a2b221e438453d87f317cd056e39780a1035a10d425c846d007218d41cc84330a4202fc05d81a72432056c8708821004e00c420b415b8e5e02840d68435097200e431a8399096e10cc05b84bb0c1200e438b818b032a1c448c0812d028f18243f3920b12d6114444d412d8c8a0ec451940a18072191438b818b032a1c440ad84bb014204b40a384d1074a10e41ec8a3318060ec618f85e0828f04b40508803007214e40a3900107b224b46288d11234e1fb431386d71a29051e0ad84db01421ca40ad812d0fd6127c2178509028e052c267925f0c120ec41ca80390c8a1c540c8818b0e2220042928811104b25c445c87f3119520461ca8027007200c420b857f27610dae330836a900324b49f085368fd710e421e83d910022f1a096c0a11006056c09684d1104a10e43f5843c825b2044050815b025a136a412c039014220440ad849f094a209421787e5099e1c0468a48258d8a00e429c90010f821ce438081a90a0904b64018039074a10e481e843d104a156c2b6896b0cd61144096889a904b00e441280cf0c6a13b4417c7ed0fe120963628039034a128c382850490230fd40ad8039102213441d2903d24460fd48d58d149043156c2b686648fe31fc4685481f87ce0e5c2fd802708da033a40ec30b0bc120461fa80a11006056c01c881107ca207434f87eb0f8215fc2fc47c18a721fc462887c08fd70f941cb803907ea18242179467014e22543f5481d89b6056a40dc0f9063e487a408d0010fca1f9c30494171a29203615b900e8fe714748ac90d68fe3100c68a47c18e7213cc68540a18fe202848008439074a182430680390a7625945ef8c3b126a1134229857f17fe26ac20b841301364b0a050c15b097600e432287170a76062c0ca87110fe613443e08c3d1492504c05085e08fe7056c29d87f3093e029c5ef48038c220ebc21e4801885e029e0538d108fe7056c3f884db072e00e429d86a9149225945ef87f3087a0ebc3f68627187611345ff83db0ade19845a5831319b51fce5ef8965072e10bc905917f0cc23b545ba82fd16951fc60ad80390c8a1c5c29d85390e2218dc31a87f10f822f7c26d86590d522d2c8078a4916ea0bf46268cf5234e0f042178ce08f8312ec26883a5149230f48c9903d22fe2c8461d8b7506161a6c43587ad0f8240d23f8c53b0876400421c8609074a2f7c29d8c3b07af00e431a86370aca18a42268cc907ae11a629d853d19fa340c62e80dd08d23ffca1643d78a7614f46618cfd1a0632dc06e84691ffe0f5a0adc0390a7614f40ad88010c1a182430a87f10c5218dc31a854f074a10bc5ef8c3b149211342648d251a66333c06e8469101a1fcc1eb942d1982330c63447f18e5e48b49b983a50c1200e429d87f1241615fc68a87e9210a2f82400c15b0a7610f41d287f597be1fa63f48d068fe314ec4b247ed872e15fc408415b807214e40ad9001087a0e5c1f283a5075e191c0d7856f1a0e24943f4c3c51a2106be8d386350c6206bc25a4647807215fc3138d151a0e34441e2861b17c5056e01c860902b615fc3f4842f0c8e0f243f5cbe30bb7421468a415b8072176c31a872f245a1834308815b0add1fa63f48cfd1a0e34441e2861b26091fa601c857f1a291f9e01c857f0fca34522edc72f0bb6153a0adc15b07ea182489c946682b71ca40ad81a5125a0f64a39843882b7182439b87290e5e12dc25a8b5f085e24b4492896b08a6226c0ad92a509e2034420a415ba21e232c0ce90e1117225c4264815a8fcb0fe467e47998e421c7c9a5477d8abe158c1d786c88eb7051c01346c9a41610dc21e83e5035a4f042b746479a0e0efc67c45db8e5210bc8de84b48bb3069c21885088a9f12cc25881ad0e5e10f22a6c4c91a0d152e88b83848a9310dc21c872f0a8f06b425c45238d8a1422290c43708721ca48aa44cf8a02140c394915e82b714740ad445d977a498a0adc0f902b5116e0a6910482b706440c581950efa056a220c53f17da250c4a0853917a211043a58bbd18a21ce222bc53d184110361fb8d0a87a310dc800849f075e069c1cf8508879f4e1c21b439f8d921b342b741f78c1240020bec5d11a79039605b843c819f1cbc21784b881430bdc030c30b201e2dd202cc0110046042201ccd111a3214ec02c861b007202840728c5100c20fd41fc840719fa3174068817d094a033c0fb83a507ca2f7c22789aa83ef0fd429f85391fc2480460b84d110f230344d786491835033e2538c510a724c9481d843109ea06dc0bb80ce82fb33f42e6817d264a10bc29e8c21186a454c31386490e9630e20bec53f0a7a036c1f28c1081b714ec29e8c3280c3039405080391a32016429d853d01b631740fb8cfd02fa1ff440480611a0618ac8cf84690302121406b939d18e9018624f806082fb186c29f845508b60ef40be41f78c3614fca1893050fe20ef43ff845b02fb011c0be40db814200e402c861b0a7e036c67e94310fe21f943ff884908b6406ca428c9081b7028401c8d1900b215d406d83d1293a32420e7c24b1af9036e0508d1900b2036c0e78d2d1921073e02383bd28a207dc1de861b0a7e073c3cd8805284507de11c861b0aea00340198c75054e073c3ca8799109a499491d85490a9a153c65b90790672332406c883681cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c29d818b032a1c4429e8c33035e2f7c1d283b0835f036c050853b08ae0f5c61f874d0e962eec0d78c3a87af115c06d83d710ee1f8429d818b08c6491c5dd4463814214ec3a98c3b0ba62bf222bc0db07ae21cc42c80a10072191438c87150a761c4422b94251875115e3a5886d187d0f5e01c86450e2e1c4434d83c50d3106be01c86450e2e062c388861b1049036e05080db0e4200e429d8c3d0d4a4d4c3fa415b82b600e431a80a10e421c7c29d853d186606cc1d28bdf035e292429d854d184d06be0ad853b01421c7c39080390c6a14f461981af0365056e1eb80a10e3a1c8401c863508660f640ad85650fe21bd4312846287af028438e8721007218d421983d902b614140d281a7087a1c7c29e8bf9035e12d21e7c6a509b5056e05080390dee1c74390863508660f6438a818b0e2214f41e783d718723084322875302b62eda219c4370bb240021ebc53d186a30e42ab856517f217c436443cf814200e431a87210e3a1c7c0d983a50bb240041ec81af00721bdc2b6856b0aca157c1e7874f112a1fa45f18be70d922f1a1e7c4c71a0d06be35281ae8367151c21e41af874a136a050c0390142115c1e786330c6a06bc21d8549074a51a42ec90010c122f641eb8c2a835f028429d8c2707b20f9c01c83cf0c6a15b42b581b308ae02845f881af0c12033c61585fb08a211344d2805517b10f4607b8b46835f18dc29c91a7035e0dec6558c4b16de0b4c92c8c4c879f115c0508433079e11a44a684cf24160f441f283d90ade1a1436b8802899f028401c81b3129a10cc22b857f200e30ac26783d917e2114422689a517b202dc1d2843d00a6015440f44cf807215fc28586450e2a06440c587e717e2149c2928417151a2074617446988ae02843f4913917b10f3e1cc8397072a0f3a219c0a128d106ce050853b184e115c05081b3099e14841d2849f0fd22f620d9c457014200e429c83d908d206cc21991a70dae1a144a6882117e111a61ec83e508ae028401c880308d21c9c39486330d8a153c2ad892d0bf21f022a7c0390fda1f045f8446987b2028423487f117e111a629c803908ae11a440180a1129a1fb2234c6350a0a06940d480cf234d115e050845688c715fc2f8417d874a153a0a3c4071a2902860a3868d014200e429d853d1866118c234817d151e2044332857f0fe2191a408c6330c6a4c020bec53d187214e428e8c5502fa18248d384350cc905f629e8c390a7630cc38a8191031630d44088bf9244605f2408cc390c8a0f6496f881088d3028429e8463187214ec61981470d1a00e432287150e22142c41885cd24321b7c314863510fa1f2c41a8a8f0a6e0fd41ec841108b62e3423491b6906b18cc2b2857f0a7614f4619910f0bf120c6050853d08c630e429d8c330072191438a81910316401c61a882f0d922fe2417c50b07b2149c20b8a8f103b020c408d15d20e91fae3f98a468d93174468a4463814214ec29e8c330d8a00e4382870308c60f643f88bf888c74dc431a84ce828f028429e8147148d056e36488870fc20e1a0a3c0a1186e14ec29e8c330072051c54787eb169203f42318c391fe644c4624815a88c71b5429e80a1007230dc3f58b4901fa051c547853b1866207433686330c6a204488793010c12505c5fc8c350ba2118a40ec0390a7a15fc8a98c351a2a14f42e98af8902314e43198635234e4c040bf8c488fd714f40a38a8f0a7630cc322871503161c4432f835b18722edc36488870fc20c6416646c98dc61b8428585190b9a191e5fc83d90825051e29e86450e2a06440c58711028e2d2432f8646828f14f40a38bb706ee03e40a886450e2a06440c587110526042c0ad86478fe630e20adc53d12b6257429d8c330a721b149f093db0e722dcc35082fd18e5051e07c81510a7a256c4ae853b18661c5429c819103161c440a38c390d8a4f8432f8b4902160c3c6248c730d421ce20a3c6450fe5028605081ad036602dc0a3815b007214ec29c896712ca26ac61e867d0c8e2f7c2298c3b0c12469c39c86270afe16ec2b783af014d191e33e84d116bd056e0a3853b02b6132c524415b8a76051c0ad8bdf074a00e432287170a76062c0ca87111492191c40e8b748c8f19148bf9413201e0bdc2f043b18c8a0f2425d83b11491056e29d8147014202dc4d5803908a630ec304815b086b15fc313415b836614e401c853b016e26ac2298c3b0c12469c2278bff0d1a450c332414782b602840d985390072051c8d380b70dae1fac21b83971022128441784350c8e1b22417c0a1028e056c36b881109421fac1e44825870a493c34c4821905e00e2408c1470142056c36b87eb0cfa1a2439381b30a7200e48d380b7034e153c28284bb243200e4322871703160654388862723022044410845116ce20745194821931e20744bc481196ee20745264801978e265c2288be28fd71c9c25585d88daf02dc0d981ad0a721ce436b8395075e10c41d28039086a0e7c2bf87e70c4e4b4c5e346d7897213e421b4435925a2494227889a86d7212491d415b828e0f6421b83a502b6131c26d8d0682b7051c1ec8437074a02840d390e1036614e401c91a7017e02dc0d687150322062c388867d205a1ce4366815b096a13bca08841482b70ebc1ca83d90c8a127c2678527104a0dac2b74147814202dc0d681a70072191438a81910316) (ReplayFast.packedGroup 6 0xbb2206cd791dee39dc1198da887af074439b872506fa0ddc94f91f2879f0dfc8f043b181c245021d6cf93035f385423f8f8a8333070c0e28978832b0054a2441919a26082c637418b8c56119a0a3c50f10fd02f628884e6814f19f425840a190522052030c37d0c261ce201ec2cb021500e60d7853d0a7e018460880bd09a219f40508a890072191438a819103161c44606803d1a72051a01ec53f00c230340d7853d182202f433e80a707560284544803d1286250401c86450e2a14e40c8818b0e2215bc51c80f9032a312464087f31836416c43c85b9182e186c64141959472303454486450216197c3f98c1a817b14fc03081af01422a2401e8039017a28e429f8c0d183214f460886450e2e062c0ca871101f2066426582f7060e31f45b68c8f201d0e860a5875a836700c4a2d41af8a7e01845e887e900720f3c03080a70a7e2f4498e855f137614f460887e9094a127c01e853b182a00e429c81af0cca1b1422085250e7206a408841af814e018429f8bd10fd24f2c29e8c1100721aa46bf8cdb14720c1c5b6414798361fcc51c40a780c214fc0a380a717a1066607c84cb243d056e3a886b4817b14f429f8c110c8a1c5c0c581950e2202f20a3c0610a7e0284544853d182200e432287170316065438883c9017b12ec2688c0d1832206c51c40a18a7a14fc0308c11028e1fa45e880a107560662050c15b0a7e018429d8c150142149c5f68529007a250c4a08039073e15bc31a925f208202f20ccc53f00c2051c3f483c917a1056e29f8061007214ec60a80a10a5200f42b2866d06b62eb429f8a3906320b0c66d41478a7e018429d8c150142149c5f68529007a250c4a08539028e3f7c60b8c5102b61594366845c82b7018405e93250fca056a05ec0bd02b717e468a4147897614fc030853b182a02842938bed0a52306c285803d0a7a304401c86450e2e1c5438884d10cca30649048a390aca18cc31a925f208202f436f888310de1a6c17b830b201e2db205ec40718b9028601c80610a7e14ec60a8811028600f44a1894101422fb43f880bd0aba04b638185f88143028401c80610a7e14ec60a8811007a10740968b890e06056a096c53d0a7e01846088941007214ec60a8811007a250c5c3856f0d0a050c38a819103161c4409688110e064b2a096c5cd0c8a060c97d81c90e0628e45d68c1b0dc221f444387cb0fc20cd41c2827505ee0c0c1788b6c814300e4030853f0a7630544088143007a1c540c8818b0332020c096809b15da268c0508147046a06bc5c483370fa61dc406341af8a7e14ec60a881106b2056e1aa866c828f40dc64840a18a7e018401c853b182a20440a180a1025b00f429f80611286250429d8c1500722fb43f8840d017a15748208cfc817b0e7c3f685068143020c01c80610a7e14ec60a8811028600f44a189410a7a30440c58199170e026404e856f15da34542078e3f21d6140c86c846d171208bc336802706b602f45d6870f163500f601c857f1a2a421409680610a7e14ec60a80390afe051c3f88bed07c2107405083bd1286250429e8c11182e11543fe875702b602740d7930108da009c01e83ad074233e20d7c71d0e5210d20adc53f0afe2fb4945841c828f04b401c855500c214fc29d8c150c8a1c540c587110a164c9462e814717da149c292815b183644ac5d64147807215fc0a3415b807215fc2aa812d00c24c9462e853f1512056c2ed8c1682b7099c32889a2825b00e42bf80610a7e14ec60a86450e2a06440c587110fce2fb420984170a4e142c29280831512306c8ae86e28143154c030853f17a24c7405340618072064438880a10e3a018409681af0f32056c2bf87e903661d4c5cd83b122c21f9c2858bc7221e105c53d808324ad0ec601c815b0afe06cc09687e9014206bc3cc875317361d3c030864503160f645e387f109da21d42639110836704b40ad87e9014206bc3cc8be3007215fc2ed415b825a028438f81af245a1e64030815b0e421df41d881b328ce15bc1f29001016e4b4c40041b38142056c0d98038876304b405081af0f3201840ad87210e3a00e48b383d9221e1bdc80081b3016e0f5c1d88c4317ce114c4d843d797b230ac22989a4876304b405081af0f3210cc1eb83b0886729ec549845312fd0f5e01c86450e2a06440c587110fe50ec65158a4d08a625e20d7c06101421c7401c86450e2a06440c587110a7a06bc8b3910f0dee2a3c61c87eb184106be0d7853d12b62574030815b01421c8401c8bf9036630d4228844d13522f7405b90f683671d3c3a58664835f14f405080390afe1c440c581910e2a01840d78bf90fe21bdc61c83b11a2906be38e864522ce0f64887850b0dee105c5478c39010620bc61a875324ae2eda096c06101421c8438e80390d4a04b41ec84370866127c26a412d814206bc01c86a5180612ec38b818b032a1c4409641af80720284352806102b61c8438f81af0e9619942bf87e703661fc21d8c5d715f106be01c80a10d4a01840ad87210e3e06bc37b86650fce06ce27684db09aa0e940d941af80c2028401c91610fe215fc37a91ec81b7403ca09887480c314ec06d81af00c20c6c5dd40618a76028406d81af00c22f7c346815b00721d343a98c3f0cca30ec231857f0b4634fa030c53b0a7a30cc17b87210e3e0e940d98a49282601820d7c0db0072)) (q (ReplayFast.packedGroup 6 0x25bc2f683f502760e5c20984170a1640740419137072e17b4209852b082e0084009891f04ce027a055c96d0156259c681837112de0e541cc853b0d7e342c4a78927107620fc38d88550faa1ecc414885911f645fc4ae84610179216629d8d03124e25bc685883b10aa1dec4a784cd10b222ec1858115220502f605e885987ea40744668943072e37d4209889d0b9a4d8a08dc461023520a62b585590ace158466d8d3d11c6227482f821b11b91886339867511e902ae86b892f12da42044a18cdb1a060dc44b789670a761afc685894f11c6249c44e871b1112143405584510ede2164414862121f2100406481c11175435e4978d3d12864206681908112ce42161b8896f1a164eac4a750818bfe25b2703c3951c0d400e1198d9291670e5c1cc883b23921aec80148a78ad615642b38561072a0e643398675116645fc45348bf8dbe22fc18a88a299f3239c67c4d0b872a0e6433986751a15256629e853b12b141d618e935e91df0fd42ac8567072e17e4477506f8c06494a826c2671139410623f8f868fe317fc3f8503b88f6383281bc74112e540d61e28f66a0670dbc1ba8d3511c5400e4b38e9b88b6242a493c5ff0c02250c66d88e2899b400c4ae84bb099a3a6c4934ce184ca2272266c4bb19c222ec266896ea03b2334295892ea007253c25f88ba9ddb399c77682331b313ffe3a083829fbf1aec3a086e29f67021492b4fad83561ce27d3c2391b253e2e165836c9edf19fc1774d1d80260fd468e4f599f1e3dbc1ff8da29e2b3c5414e8f589d370e541e44e3f873242047ca4df59a7e0084295809b0a8d34fe2928cfc9a7b0e541cb93fc8a470e5c1cc8522998717e441948efa74a20ca473c395072e330a3f9c1bb11de193c3f988e69a6b4254130891e9a6717547d64d258ad615642b3856111b9347601080a29a330e5c20b8d15906624ba688c2e104091e462fa883282b306f44a1890b1176253c29f80ad06e204dc688879102b134461ca8399022a045c685c8fb22fe2572201c3970805341e2e991c09a0725bc3a1896c99fb0e5c1cc927899f311144a14cf5919a14744a74ced8042004c0514ce18cfa48b266dc615072a0e5c060843e999f0e541cb8609087d33260a1916a92d3146428689688bfb0e541cb85fd0bfe10fc49d4cc38c1210da4a4c3950732045408b88f591ea45fc4a44cc1a30e40ca65bd2c5124203ac0884cad864a19fc1bd82f105de06c409094750e71209e41393ac992313444294c8f8a3a2a0a4e2ca9b063e2712641d3231cd93206978818298fb15fc2fa4c75801e00340b6814e98e71ce427c88248df71bec377873898d3102c8004c5d8cc21aca62acc4d05e5314613e832e989b165c34491f698971bc481f4c498b2e19f48fb4c3789de1b4a4bac6091375140e4ba8502983f15fc3564c0b8b7216ec39c4bf79ef610146d14be18d124f725e8ce271bbe0a746fa4b8d856e1aca5bac71d0c852d7e3a486b48f571eac6ef4b5d89da14c259ac6610b092cb621d845c8ca3191c3488650964319dc08b901d22012c6e24c895b81de21d245cc8b912b60c0c17e8b34944318d423b49ab8e5e1c8435a43e981760fa24d4d47b1cee15cc73a49978cae19742b7498f9d261a4c74b47118ea21c424adc9fd05f2288249ac37d017201f40db49259e6611f479e48b9965a28341878b5c9137385c2438e10912b01fc20b48878b2e19f41dd46478c8e369a43bc67f05e921ce33e84b490db384c2458f9e90cf103c90d4863888a2eb2237c3950756047c237484d8c5a09ea237c4b508de15ba422ce630d22399a1f4c3e92001126e2628117203a126a420c74f10a6401c1dd48398c12500241bc67d0d6920d605b81f689331a2424c45038a0639e2418c4ed282520be1d280e488bb117485e45c980fe172411648258c7211da410c6350d3b13b423b44bd897a1a7240fd41f201d207611480bb27c9206e2aa85650cd9205618191329023159423b480198de469a3fec54322511fd631f82908fe3112ca1d47eb8116495a3f4c25120851f9e25783ba8fcb0cec14847e3806650223e7c24b24d61f8a3e0ca4d1466110c51c47ab8f5612342448e968f573a6c2458e908efb1d0409c851724ad1dc605690028ecb1a0c17982f505020cba3add0d5026e462238cc7a70f5d1c5e6358ca119491bde114822b003a1bda16bc23b0f56187a0c7c1f1031d090e2a9855f0cd9080610081ff0aba4c5a0c7c6bd0436090c0c78193066e1f3c16b4715845201dc9f4424384361af412187b10f5e1f0c3e6917705ad0c861908d7e8e230c9433f86b48e1f51c46fb46f78aba159414793b48ca319446d546df86260c7c5a746d7a82645fa366c2af065d1b2636493b7146d1b26188831d13ed11a609781c32295100e1fa8469106509e620284031b51037606e82788d3339b41fd8e6a8ca33e842038f828c8f3e742038f7e8be31cbc53b82f28bb716f41f845d9a6de06da2a7c5690ab617e22a6cd8b1e620fec7974547882a471420e43cf879e478a281c1df12ea13a6790829b1c2d139e2bb8f38811b00b40f187650119133e7bd84071b45130626094871f4e10046db44c19f7e37141fd8fb2894b0f3427444698ace15642f8446783b64632231c2390759117643a8ff088af2fd45cf84c1145d11068b68d7d1afd10ce1bd811d26d219fc178427f84fe) (q (ReplayFast.packedGroup 6 0x144c4a18cdb04d90e561ca851311750e561ca83970851144e1498025002604344a780fd0a26107c703452181fa382a289c3971c1104be289812f12da1484826891e8a430e5484a931304ca23ec47181f10a41148e05e84cd2265148605e8021099a0e541cc8943015e1ec43bf87c32366257433e84b91176044c0e181308a27031484a445b8e9e1ab2097c02108b60c9448f8323072a0e648bf88bb038602f426685130fb61dfc0978131022e252407e88e88a2702f41c0445b92da425422d80bd004213341cb8265216e027c08980d10a9a22ec49781c30262105c2f6877f206e452222dc021123e1d4469a867f0ad600942ac8561276a1f2435782b70cd9046e33b811a887f1c042fc40bd817a22ea214d3fd128502f684a80d10852099c05e44298ace0e5c2ac8d190bea17cc3838414879b107c73f41598e9250ba05ec319123d027e33f82f2804302f4010892f1a7e259c45d809f1216253c4b784cd06b223349e480bd013e242c1a9891e828f193418890a0817b25cc0ac894f12de192439e81470a7e02f42b585590cca027c1ca83970732242c8198d0b08b6259c5a18fa310fa22cc2148fae82b30e5c1e6850b0b9a253c287841302b10f364a7896f0c921cf40a3853f013e13341cb8399121640cc685845b12ce1aec371888310fa21bc45993a70c06238c18d8d3482b3008404f83970732240422d892a828f02f42b585590cca13340a38fc112860e541cb83990a9213520a3c147129d02f64a78021013e0e5c1cc843f079a05644b780bd0ad6156433283991f1a0e5c1ca8f6b12ce11844a18395072e0e642a4895c879b10fc1e6856b0ab219940108395072e0e6466485210bfa3e6c7b58f8d09be24ac49f88e7215910fe1e6856b0ab219944b78395072e0e6421f85130a4214ec32488cf279e14447c38f6508c2107c29189628a770e647cd8f8d09be232428e93ce8a4315ac2ac8665013e25bc48789070c92143c7cd45138ad61564332809f12de0e541cb839908b6148448789030c923daa21fc09f072e0e6474d8530879b15ac2ac866512de0e5c05e8f7682b3149c22d8900828f25bc05ec64912e5008601080bd028e15ac2ac866507ea027c4b783970732242c22d852d12e619247cd40bd87ea027c1cb8399017a242c22d83590a5d02f60ac88e719fa10fc1e680bc887f008404f850b0a1a146c0a38cfd120e0d64464415d81160572182c675060a1a6a1e6c967079a250a201c66b06ae19920acc15907ea15642b383970f2105660688d1c828f0fd40ac85190fa6233a055cf971b4e0ffc7b940218042255404f890506b225bc05589510e8600844aa809f120a231c1cc839708b6252c1a9891f028e2362055c8d912de02ac3a2802112aa0e641cb809f120a116c4a5814706b2231a0a3c1390a2a1faa055c02112aa027c4828399072e116c4a583f5123e099c44c8ced06b2231c04388e712760f342228db280430e5c1fa802100261b5421f8621080602ac48f82670fc2028c41940ab813e2414055896f0e7a051c21f86210806239c49d851311321114056911311b1144e1b788e712760e641cb845b1296144c35d853b04ca237c301909e8807231c36a8402887f1b5421f46218ad6156436a866507320e5c04f890508b6252c28988c71f3617f61aa864e813f027c4a741478bae236204fc1470c4215ac2ac809f0cca25bc32485191f36051c1fa809f0bfa14da3f0c5590ace17e22fec3f50ab2159c1cb81811985100e0c08402828f051c2fe88cc830b06149d141478c421f84664894f12ce143c0a347e1925e253c2858527028f18844b78649028e1af42b58559013e19941b883951a16259c47d853b02761f8487287f312da239c4a193af085210847d147f39a161cf42668927107a21bc9d3830b11751f86324873d0d7a209a0a3c94f072a0e648bf895912de188439e86bd0ad6156404f866506e20e5c324895d1a16259c0a384610faa3ec47d2883f0852249c4a188e712d91f4e2858cc912d117f62fe8621813e25ca2fec15119ea18842fe88b08e3714fc83745fd8c4202ac4b7873d0d7a04dc1b888d90e36237c66d8d35127641d47d9853f0fae226441d80b50bfa09944a8471b929206ec09b911f0fa61e2c9018cf1127634f444c462192de1cf435e81510ad6156404f86650662009400986490dc621f43e591b704ea042438d83690712188238dc96f0c92027c39e86bd0dc622143c5888310de04dc266871b22ea22fc453869a8e371fcc4514621a1720b3a291c549128d10fe0a888ee82b3056428f851b12a9056649c851d1251027e4b7809f1a7e148c09a8cfd0a16056421f862107323fcc9d285590ace0e5c2fa8d148c4315ac2ac85670ac2099c48f874524ae24bc04588dc887f027c1cc8ff31199056604f83991fe6233404f8d3f125e027c67e850b0a46069c198843f1a06333c0ac443f887e18841ae891e887f00941cc809f1fe6004c084894f19fa142c29181a71a7e0cc4266856b0ab20e541cb866b1c7e50dc21f8159913a021c0ac4621813e33f42858523026a22742b585590ace15847d988dc8857070ca0340bd872e3dc2055c96f072a0e64310409f92ce027c055892f017a25bc3a2894f0a1a239c4a19315210a20b430187e111c644bc67040bd925e253c2868d35123e238c4738943085633e4826409f8156) (ReplayFast.packedGroup 6 0x162467c1c3293523364b0936b12311e6608a811712be0c8c47b45638032075c008805701a222cc72b8621106e086c176879911f10bb6310823f03ba07642b181db1ede0bb49da81a50e4e0d34486831f115120de0eb81d903b623323ccc62103ae07640f88e2c8c9b18842b681dd0032075c2ad81d903b6004424c879919a620dc02b80d100ba22cc268866b260e07c445288e511fa23cc36f864d1dd920de3cc81d903ba126400c801100ae034445988cf071a20dc45ec62103ae076447c81f11c561b7c45e48cf802200640ec81d700ae0344459805d0f32077424c8621047e15b401181db04d60e1c45d810710d2376472f8e4b1c56398c46381f120da32cc776479983b2077424c8621047e00640eb8011119e1e6402b80d100ba22cc46c826b1176234a46cc8cf0f320e3441b88cf0f32236245ec309117923661ad835d0ada077401181d70ab6004446e48cf83b2077424c856d004600640eb855b0022233c02b80d100ba22cc26888d906ba0d6c46ec6652865236631081d703b2234e4348e2b03e223e2467c1d903ba1264310823f05860e24135832d19223ef2466ce29041a391a463c1d703b64d9a3ccc1d903ba1264310823f05860e24135885306590e1e35d81dd03b2231c24c84d5004615b40ec81dd118e126484186bb0f32515c2ad83870cca026c46d862103ae076c1338a5d119a3a5c7498e311c86394c7468e5f0aea07cc10e821b065e0a4c04948cd8c4207640ed88b3065e0d54484821b1d52082c78448c78f32026c35d88db0c42075c0ec8267065a21a447c88b320111c2e38584168f33236c06883870a9e075c0ed840c8d77034413388c711b6004435d81c700461e640c182c102191e662858495070e1d3c46687990d721ca431385cd123a446c4b848cd870e236c00c801100ba1aec0e38621004607641b283230586324409388f903e20334465ccab195e06da463c38711b60064008805d0d7615b4011856903b205940a0816d02861b4c133930f0586324423c88c7129a52441058ebe918f232c48446bb8022006402e81c70c4215b40ee802303ae07641338f6f01a2033445988bb024e231c46481b702da050c8cc816508f2232c35d900911e1232e31081d703b6086c4a68e411baa120c72248c99956328c1068c8a918f075c0ec8c8d195e22fe1068d12917719f426892908d771aec47f48b383b2076c459820f041235d41198eaa916707640ed88b104663a8c1058ee89163359c1058d9490ef06a47d6448783ba076443b4399890e0e62453c0b718d1228e3a88cac900332ac400489d9fc24802143c56d050d0a0e0a2828291330b2c86447e78b2e1f9a3f2c0eb0fc909fe08e827e911319e469c43e98c1a0fa201cc0391a5d221601c8ce8910700e464b487f8072318a42cc013047e188485d483d9fc650f2416c31d268920a69888e6c904f0c749ac46358c6a4a4a143c683050d1fe628d93c48fe706fc83147f1860646b2385c41d0a4e0fca1c3c621070e1c2c10d88da8e170d64484438786be188411f826906b20d841af82ff11d61884484891d12820c3489287af0f5a1f343eb838707021c2c879475d816e400235dc1dd03b20bdc1808f6f11e1061635e87412382061488d453f8d721aec35e93d4892b509c48e4387a84e0e1a216c53f0ff247243ae849508591ed63da882c8fd706fc88d47e194ba3ad23e9c49909a91f0e0ee81d909321e4419194568f2307740ec84991ede515a374c20d041e38d2371cfc31d0a08d477f46218c42238413286e28c9f1d2c8a146218dd2193c496896b11c21884a52464f91c215a4310801f0dd20fbc2ad86e30bea0344419864e8dd31ba437147819c9e397414b8ddc8dd3156c2b486e90f0217cc4708261025e0da404d852708391e06374852511c202d4233801b025e09841b1809b038e050c3e146e991c2098448e88e1016a119c39482610dd21e043cc809b003e18843c8850b0a8d1f0e011801125811e660ee81db26111e4647086e904c21e044b289090d7e1e444b8942722351e4647086210136007c29585468f03247437388cb12d606fc47080b508ce43543ef878b12ca44644b8801b11d6418c4a646e981a21ba2373c9650dce232a374c5cd003e15a4470862107e6105a373c5111299183e068841680b301642b680232106231448a88ab1232183c48d46e38032004402b469b838a1fc2327c1d70ab615a40ed85f514ca234a310c0c10c2a119a050c0a110fd183e07c8e208bfb1cfc683412f829a04ba2b5c60f04bd159e22d86b30cfe0ca22b0c6e90e161b9a2acc21b0c0242ac30f454981f203f4534428385060d3219bc13b0d7e0cdc11e87a90fa114ee24f90e8892f0dbc3a28673241a125a291c24b04d514864fe85d31401144e34f86a50e7113365f38a7b0a2e2f7a23ec72f0e421ab223dc67b0b3910a63a092af07050e6623e8f86872f121c23d8f8c872b144428e8c3e864f06fc0de8994825f07740ed86d1069902f63cc9006804b136c8b6402184ce0cb2009cd2511760e5409780bd004223b400983270646247c47d81c30f02148a009c021025e0e544768619017a15642b380130cbe17cc4b985d31e75004e4a7839511da22ec09780bd099a009400983990e1e51c4084835b123e1d1c234439591760e54149802500260434290894e872b0e5409786191176)))) (q (q (ReplayFast.packedGroup 6 0x32604183cb0a1606ac0d187ef03064aac04a86c88107109400385410ee6020c28781e11695020e2168773084a102428581ab03461fbc0c1809b0106001c064814703c22d420a3c35f03c22cca064c409028e241c39a81c5084202b43b890cf01921d143b787dd07020a845a88909169910862a085450841051e2a08545120e07140a38421982a306c5a2835905420a6c5c48cc10701051e24484090e6a150c2a08771084230cc61f8b4b1876051c2f68add18791086210841f0912120c20487350a8614e427181e116a22d244718497121317b456e8b4e920f07844c54335934a2d1c61782a105360d641af8b8b17620cd40e2918707011dce212800703c22d1a2c5c0ad0bfe174c3b9442d8fde315a212c50b0356068c3f78183084a0adc95582c3012a344c62b8c6f041606c439882f11912326c646848305a62dba212cc4f0b1624141aa835b06c2102428581ab03461fbc0c1809b0a8615042a281191a0233ec4d28bb1171630346138c21185e1d040e2912f015a107c212813b085a1f5a482c7ef18ae123468d458b8b161c8c39886ac8b17162c15582bf06b60a4c3f781510a862cbc69d8c7f193e3344246802f01b204043ba87b7065a0b44828458b8fde1c8c2a187310d622cbc69d8c7f091a344c2c58c2c9207003400e810c8fdf05ec28587ee800f001c57892db0a1e10242858735034606ac2a281830106026c4c28aed16060d7c56387710c9e2bfa003c0f302f64aa4481800718cd240e2a1854115f22bf42308af09203112c60648ff999a05ec14d8c788d93325426f8c9a862f1b245d48a1d062e2cc238bc5430a824aa495d90a70e2d1fbe0d181ab0306317c079800688131fbc204854111fe2ffa3f7c7ef081224045d2890306c22cf2481ca330386150c5fc88ad17e12406204854117fe0d7c47fcc050a1e2fc247ec25f03de0ae247dcd37054e326a47cc8f9190e31ac14e8c7091f3328466a829b194923de2b285570be9232638185f68813102467f83f71a01102694d8408902f190c2b4480d8c5618b468292bb199510262a085452096345c2048c5e8fdf15043f78a8d1506143454847ef8a824b8c3fc8bf08e2733cc464453d85862032270c6250fdd12462f285eb0ad1109e29e87db0fbe1f5c40b87d50336108c21384910e26138424e44918a7a20ec24884ea91eb179c2f788a091e7112c61548f186b609aa477c031229923b633086590ad123ae133886891d32f84473cd7d22d9239615b828c91c7112c5a648e19aa6366414e8d8291bf0a9c6f7485f8d8a217a46ec4c52709236e10d9447223d231629381431189236657889dd097e2be204cc52701320f8420a48d3809e4b520b0c51702c123363cc8182918f04f40c148c5838e424a461c5ff265d230605f8026917b35f421d93ca874748bc1d148b7903e4f2c6bf48b38e5e1c8435748ad81fa0c3c25f8117251a0e02455c593232d0286050811a8027004c4cb47e380261f8a0d9c01303650e7e009839e8743004c1d0413d802604f2454c01325ad2296009937c9143004c9cc489f8026441a44bc01328292236009920a90ff004c97f4837802646e2416c01323611f0e0098b368f33004c8a74791802643023bec01317791c6e009905a8dcf004c82346bb802640a2326c013208917ee0098ff48adf004c2fd40278026009a2b4c0130add158e6368b4e8a7f18f42778478892b01a4011c23301190046011801102190e1e88685aa85db006446d421d93562b72097c5a51059041e0ee81d906463dba02ccd4f1c6a08dc71440198c42193410d801900b20d5c48440598c9a01641198563020e188411f838904d209ac1c38369025e076437385311b92082c6b941078c4208fc1c491e680b3158c1c480590032193424a82c305820bdc310821b043a041c3e1891d11f20e040f887db0f3e0842083c2930c4207740eb81d91d2638c47298ddf1d2e07cc06c85750c5a225c5b4401980320044176810700ae034445942ed8c4208fc1c4853f04d1041e310864d0436041c1768569114a0c4c4724569860e0bec4504107802200640eb805701a201642b48e5f118e041c81086b30f2222f2083c62103ae076471581f11cbe008c0088387020e1e446ec88a511ca03dc461464d8032075c0ed801100ae0344326853f116620dc71c453f8c4208fc1c4853f04d61aec197464d80b218840ee81d703b2076c3268e291c8e38dc721883703e238e416082c31baa32cc724464d80b218840ed871b03e2082c78487c311f10166310823f03ae076c2b1838904d609a41c3853f00b2193438d820b1c751c6e0ec81db1d4919360ed8ef48a7f004c310823f071209ac2b681dd0ab60764669832f06c60db433f88ad05ea06c435b40598ac60e2402c8621047e479a02cc621043608fc2b1838904d209ac1c3864d0a7e08d4119871b10fe24241ab812f00b114fe2b1864d0a7d1c6e454889f11560d5c09781bf118222dc28b91188a7f188410d823f071209a4135838703ae220c4848357025e016444f88c1116e22ac0df85170efa08dc88c40598c4208fc1c4826904d6004400c805d078e4c4c1c382f709760dd40ee81d900b21a34196853f0226045c17a893d12c224644ab86710c061d044468ffe8a7f18841ba88cd119e19cc491891b118a244c29f873d027206ec38d405985ee12ec3cc88cf0a62) (ReplayFast.packedGroup 6 0x1c0c7c541398876451a08cc02d0056376204ac61b02dd00f64d78c02800f30d42238c108003001c68680010272104462f803d07ea04640da80951a26177c01581c51926061c06281ab046632e42df81d304560d3c13541aba3d64b620c3c0071a1a000409c841118be344c0e28c930bbe04640d58cff030e346c136823f10b632e40e9c24b1961071694f80008273000400392971a19046600080071a1a4a5c09c8d09023233ec68081ab19fe107c2a28aed000217942f681d3000e04e4684811919f6340468983c1253e324c62f8c29035633fc1fd803d0c32173420f81b50a8215141198cb903da115460a8bad1836201c88c876b038a06fc04741ed84c60d3c11541d38002001c6868411036300c406880e3a05e028a000c1391a12046467d8d01035633fc20f80e3030e346c4068d170af2000439a87230a8a344c31383c1036100061fc85b3083e1cd43918545077a344c31383d50c3625143c783a30ebe00041e941ab9a0204e4684811901c6061c68d880d000e343496492d1035632e468b8c5f046e16d468983d503a6212493241eba02e00b48f541b59a2606d468081871a3615d41ea81391a12046467d80e3101a001c686841f19fe4b2496881ab1972345c62f8237080e186c0e9836a836b02542a28d130a86150459f8b411a0a4aa42388c770aae4bb42a84139830e12ec09c41b18c362f4a0c3c1b11a12150c0c38b2e807b01ac034803c836331bc65d88bf19b906ae0038d0d0a8215142c841a38c5a0b4c98c90051ff9064631581d28313157c33540e3871e33ea04ac0e3269e0252071c293000e34348648c9301c623e404a82931a26082c6758cae82731c8c2a187310d5a2cba071c19119260b1404ac0e30e621c8c35780950a8606d40d881a303562cbc26a8cee81c702546898c6f01c6082c64640e3812a038c663863705261cc40d88c6f03de0bcc146800f239d038e0718139012a0a7c67b829b191a160c863413981c603cc13a829303621cc49a788f918de07bc17a8cd281c7315c0038d0d02fe4a8a04ac0950526280a04ac09518ae0a84649409585ee1cc439180e30d5e423417b873101c61c8c04a86b10a862cba071c00725c2343204acd3b0546327a041c2fd16b500f667f92c91971001e04180e3007a0254003854309aa04e432f8b470216315c07b8a8c81c7150c0c48b2f010607ac63781b11a2606d40d181ab01c507ae0c4808318de344c2a182c504162cbc64f41898106061e39187310d6a0b1463792eb1a2504ee18d921c827300f451f410f91e63032071c20d19dd00f604180e30906001c01e8c5681c7020c9558d0481070254285872b0e46150c2a085450e12020c8e2801d08e6038c68d84811a09038e2a08c27000e1c8c395850b012a1c2420485ed01064b242a28867151a15048e28543027230346108c2b15e217fc07188f3134a4a7c51f8221031206ec08b810f03c22d1c1ae8bb121aa1d1c18c84272211043e62c8c6a81c732fc6328233253e326204ac00701c6025461740e38a820e54071850f152d038e2a080c9872a2a4204ec50f0a222a5c2f68a928107020c04e85410a8a03242888c1519fe107c08784811a350326041809d000e150c2a080e3151e2a44230810f083e34a469192a90191043e08792e90191043e69b90591a41038e2a28a88813b027469592a91a6203262468c56813b12046984083800e020c54685410a8a303461384e3013a107c09d409d9a26173404a8c2f081217b46158af10a82309c271809d168e139426f8545181a04ec22589a50312038c5d881bf0191038e30e82b903de151460685ff0a86308429c810f01c620fc0c38819093906261b78375028f2ec41308b1c827715146068409012a30bc2f68c2b0bfe173487f8bb106a604ec1b88b8a8277043c2a28c0d0bfe173439185390e6244b43a1928f1859043e2a18c210e461cc43398677185a4ddc5b740e38a8a30342ff8543184206c429c87310a82108c30e916516de0bd417992a1254e23ec66240c98a8a30342ff8543184214e41b790d528761f7c211819b022e28fa04ec545181a17fc39a81b506ba0d5c5d88b8b031243fc3ad8b1d083e086447e4083800e025461784090bda1cd40da85430a7215042a28c5301062bc41ae8357151a30346138c2118562ec45c581390bfe43543a386bf0eb61f7c3eb818904321f5441d8b1d09d6124c47e4095800e2a342a0810e8107001c6948b47010631845468157021631e2041c1ed192a0a9c14e8c7901c63332003c425000e24145a38083000e0254694842d0812142c0d581a30fde060c04e82a7054a32540f58ce4812b001c21684250812142c0d581a30fde060c04e81510a8a219c63d85550aca3fdc8448d1b1a0a345c64986dd0ef1001e21692ab000e120c68240078a1606ac0d187ef0306025404184250812001c207870324a2325431b88ff168d001e28581ab03461fbc0c18095000e10b421284090a1606ac0d187ef0306026c2a08c27185e0d645c586bf02760cd464940078a1606ac0d187ef030602540418425000e1b5440d8c7b192a349c11a8b47197a4ccc47f40838106051c1e5842d084a142c0d581a30fde060c39587230a822d1c61384df0192108447d8d3722464b3c29944218a861504238917b0e2d051e216850b0356068c3f781830906241495580951935)) (q (ReplayFast.packedGroup 6 0x8dc7234cbd845220dc24e48ef800223bc0db4cbb80ba4cec19a833f04510ab6344812505e60ab424c4caf9dce3d5c11b8d9298bf32bc1bd8c53067e317a65cc2e3036d0d2e1bd81250d1206dc1a581c499632c9458d93cb093132be1bd822b093a171c62c4cad9eae3e9c72f4ca585664ed2651c6f10b7617e2650c74f0de217a44948c74993f19f409348fb824a0e3a412c8fb104a0a8c70f4c9b838225fa64ccc9905320a946f94c999c3e0a5c7924c978442350264ac36927ce0db263fc031205e31fa649c07b265931fe4158c66932f0db463f836892c7265c4b982dd06991b2e1a686cb12c532364478a3e991303dc7004c8784fa0da23ccc7990389256e4ad900e92e70de40e287bb83da25ca0f2c1e50f761192637c72718dd24be497849c8163460c49a91df016206da63ac8a10d591a06023874b0d02071227bc34309ee31d263fc2ab069931ee2de808098f31c0c2bf8c778a7217ca639d0c30d5e19fc1034c71989210f2629c5c718a531be2e5868298db1b449a64c6b8a721b4a414c8291ce9253e76a83d7129d0f7e20b841d07be14c2634c01d0d52134404c847310fd319e01891c70b2131963f384a90791318e2f785e70d05199e2128666906f005441b4c61926a4e2c6298c5f836e316617181c48d0315441dc86810f21315e80790e898a70d041154c4f884e420a61ec3dd200130a6599864b178112be2578431036d307e6e186931b8d305646286d28c631d443184c0b8aa64ed25f4c4250cd6154c3454be7838e060a5efc6f30d8a3d2c1fe462b8c560ff24acc6f312b12f4e2f1874b17a317a43788bcd8d0607125e4c727067a0bc25dec365050a4c2a5d4c32311da1aba14fce671c960a7c6ec4b6b85e60bd4155832e96af157c8414b4388fa26ac4768328929739944a58e04968323b43564b3f8cfe0c8c0ac4b378e92108258dc4bb27ed2b5e1698204951f07141698683040929a60e6832d05be06da29ecff10a7a42f2041cb330106287a4f7c727183e265e2dd89738d9615a24b8c7fd0d0a15a24b7c9fb06162caa3b9cbd10ee64e5c74b43c39cd20f0c73a496b92d62ec24b6c3ab0b3925ae50f84bf176d25a692e84eb111d259e2878bba92cb004c45949638d9e15a24b0c37d0aa2413a4afc4ed258d1496292841c81e303c42b78b2e92bb0dc484149598dfe07124abcd930d2236524aac53716ba105a4a9cdf71e6e123479e4951891612247cd494f8aa20eda341c6870d0615a24a6c16509c517162e281c492970a6c78c4949847e188419c8225128f23b41674945836e1ff409349438d421a9c0e249418b7e15a241bc01d024d1f8e3f18836927f2004836493d8952136249dc703233524e61d1817102ca23e249ac33f00f62faa497c33f036d24b61ab907892571bc437e81c492531a8c35581c4924f20ec0db492380364ec2257c04f095d247e03b80c2923b40940db491b8bf21b042b449198e9e23b448ac8a10d5d244e2ee8832921f1c9c0ac490d80fa49ba485c58125b924262cc8d10920f23cc2f9490583de32ac1fc82e70a7215a247fc145036d23f6393871d0d5d1026204902d0a5923ee4128ddc9017202c22c48f9824e06da21fc57f087d23ce45082b891df129c1da442da0861664204922a814710b405148e3a5221acc2bf88a091a704f40db48cd81a6032c0db48bf93de484a455c1c70282060a448c64d0e1121e61cf87ee90cf0db49ad82ce907f0e842824501873e140241dc0e7024d20de8f782ce904b0a841528e8a8a0f1cb4283480d8b7e4dea0f5c23903d5201e1fc828c8feb111c54447f396722d142238b4c8eb71d6c3f98db104663bea3f9c235047235ea3f7c5c507e513f627e887689ff13fc1f94799873e061a3c7c06b03d5025e41b802708f2025c3bcc3a107c202023b9cbd1054e0a6c79547718ee20a8414a8df28ee337ec14d8f128ebf354c73081571bb11d6e6ab8e7d046e38f239cc149028a009a39ac2cf067a0a42257c4af22891cc603e83f08e573d847bd47238c0250d238dc1c7071d1c5e84b85bf082d06fe28e81be8ac3192428e85608e2b216412f46fb84961722026c04d009206da36ec1a720923f9c306843c82c7010c029804102c51b2606a81b68d7f0d140db46b788862bb2358ce111c1a120470b463f818240f231cc07b036d18c633f93768ba318c456b8acd0ba22b6a318cbcd1792175c5f4462b87de0fb42e285048c3b15fc928881b0c6218cc27085f28bff19f426886b48bbf1a2409282471636009c41b8149036d000600088d28bb300048a64591800223ba2a8c0011155151600088cc89c3000427045138002144a2a1c00112a5150600089348a7300046054533800231ca275c0011049139600086fa89c700042ec44df8002454224ec0010e29125e00087f480c3000403043b180020ec2219c0010865124e000943e88c300049de445580024ab2216c00127dd109e0008638884b00048d34423800237c2210c00127b5102600086b687f3000431f43d580022daa1d1c001231d0e3e000919886e300048d0436f80021e621b5c00116ad0cd6000905684bb000412e41638002058a17ec00110f10b4e0009086858b000444842b980021c6a0f6c0012061074e000900a81c3000407041c580021ce20dbc001036d06fe39e938e836b06fc9d087f2830f000431c932682df) (q (ReplayFast.packedGroup 6 0x75c16380d5019a011c69680350aa6155415688390776189c41a87250e9600840db813d07421d6a010c2c7008e0ab441c86270e3e091c6968553204600d48fe83c71082008406680d504ca03c49a78ca5140503c60d282c71072189c39281d704ce0cb447588371076049c2718caf07aa03c2156c2471a5a154c1638047204600d48fe83c71082008450182651afa099c156832d11d633823adc07d19d9008669685550aa6280c81182c7008e033406a82651afa099c2e491e5045a20d420b883306f201ec98e83bb036e0f1c1568c91095a00844348f35124a2fc2123c75b0c12181c30287370e421cbc13282c71afa099c06a80cd12ea011c02a83c728021ffc47489ab0d5a0b0c66982470ab6177a474ccd5024a23a23ffc73703b617249f58417106601ec0db8125168629e419687fe91d309941638d7d04ce2dac66848478aba0eea3adc75b081920161b4836d04fa0d323adc2c701aa189c3a787250e3e09946be82670b9211641e3841710660ac43ad87ff100a0cbc6be9461240a39c2402c32f0472082c6b8946124091ffe67e8e568eb71d6c19687ff240a04942c6849c8fff33046e1475ba89636522c6c2f318a20bd222cc2c704ca172441a931d0aba4cf2163c0d1058e3da416382650ffe189c303872f04ce11648118d0505ee1abc6854459881a26a416380cd01aa1ffc31386050e6e099430c80c50b9220cc3ad88e91f3a163448e868d0b56211c4028459083e3dd248ec2650ffe189c39b82c70e5e4c4c1338ce491d332ec744475b877a4cf2163c2c704ca1ffc3138a770c0e1cbc13388e920461d6c48e48e9858e09943ff862714ee39a411c8daf041635aa163c2c70ffe189c64188e91af1320e13287ff0c4e18141638c8314ee033406a86070e6e1cbc13381db0b924fac20b8833001a007403d8bc7036e0f2426888371752280c086937b1ede4d246744c8399f623a6811875ba69e22ca2c4c23504723602163c26504ce1ffc3138cc30c0e16249a7872f058e33846848a02858f280c81185c923ca105c41982b1058e0d5429b895317e1162630c826504ce4c4c3ff86270e6e1cbc3ad858911d217246bc48e9990623a47364cfd847222c2661c2650ffe189c302801b140633ec06680d50c0e4c4c1338619018a33f45018a770e6e330c6418d7914061cdc0ed85c90026105c1d8937b19d3140c59e4cc3846a08e46748cc30b9236041058d649987369c4198cc3041635b267ec7370036280c67d8a77065e33f2681cb2f1ab933f667e8c831a26172449b88691afe2cbc6814d13882e0ac472b4cfb877a20a411a8239267a33ea3ffc0d10ffd344616f832c9a1b0ad40864cb3901e0b041558d0d1a2208cc6e88d4d19663622688cedf1e1e32cc6f64d0d9bc63a846598e54999b333468683fb1b9a082c6b04d0d9f6a082c7404cefa5ca33ba683c73906d1224e97288928fff099413393130e3e1c943a787ff19cb1d6c6728d2d0aa6342c682d34f1e7533962c48e768fff099413393130e4a1d3c38f875b0b121ffc7348d2d0aa643d448ec91d0b9233946828d0b269e3632682c2371d4e4d3c1068ee2923b105c41982b1269e3cb23ffc61904ca099c98987250e9e1c7c3ad85890ffe24746828d071a5a154c685934f1b15342e50182f71a1332944344d0784ca17242064d0584ca172411b8d051a5a154c87a8ef51d4a4d3c1068ce09a0b099411b85c91c75340e26a8d5c9a03154c2af8664923b031420b883311d2280c696855321ea247466182b1057e363a661c80b1ad12476501871f018a332c9a782b31e5e4ed453c48e99aaa03146658e6a8fff1ffc2e48a65140634b49a782b30aa64ed443488e88fff39b420b883305624d3c798458999fa035406685891ed1117e3ff845e8b133e742c4891d041e082c6cb8d011aed24760ef85c90466083c10589371a023ab22c4ccbb1f3a105c4198da904662f1c02980550562082c2c48efd1d963d1c87a81ff05be247265dc1df14ca3f1c107820b198632ec7684cfd847208d40ef80d5019a33f42e48d81041e082c49b8d651a0343d402281ff05be15740db807d07de33fe1f984f5083933f606a80cd03be105c419840d0472369c5e3805300aa0ac41058d6921ea07fc81281b705be362a674c23903be29946dd820f0416330c6b78cbba1ea01140ff855d05be324c0db475b8eb620a4696855321ea32ea672cdaf046e3be265dc035077a4d3c44988691da91d6e0ef8cbb14ca1d6c1e08f0d046a08e467d4cbb8b92105c41980d519ca36a41198ef7197633a43954ce583be339411a8239197633ee532875b0782360265dc3bd267632ec26c82b1045a002c76a855d208633e6a30832e99ef107c22c9231240d33d62fd832c99e70aac3e94cf1908614c2405c03f083e202a5cec31f06322e72036c5b700d9210e1b68369055631b2036c06d083e210c01f4cefa67617ec5b54ced8a624312674cf69077e3e4a672cce519d208e4675cda3077e366a674ce71077e39a2672ce6d0472367a670cf3b1b1608dc77048e99dca364411b8f4c848f1a2447481ed048d33768b68b2e99b70dec2b4868307f24ed266ac26719a323ac1968936999f1a2426a4ccd9aee0fec7654ccb883e46a4918845899933a0c7df82391b6d331ea3e8a1e998b08e479d4cc39cba364411c8f4c998308e47494cbf9abe) (ReplayFast.packedGroup 6 0x1084132933b2306165406680d50d0a48ac87a92390b9a1ccc33e8c49262649bc3f887e5261a20e416086a3128602ac930908326e251644478bd717b62e642528bce90730084012874f2676188c2108c49262649bc41c869f01562d542a68bc690731a1401080250e9e099499d91832472188c21080d5019a1654399867d0fe21f9498682cf0066059408447f1866a23e2342c0210bd200942f187030e9e188c00c891507ae3282064c3d709c10276342809d01911a166178685184d1cae5ff8bf10a222a0a342c517013a2a322d4cc1506d114fe15a88c489ff1a24092900f031a15a4759828506c911be2128664877f0f7441a40ab8e5602ac7b183c11f2102ae1df9034804b033406a80210c4a188c13382650156076402291cd1afa43d40ff93130aa615742cc82d30d02328c012812100aa0f2448e807d28fe06da201c6df11d20c3418a8a22876b083c13ecef50466369a090d33b0b2a1fbc27f836f118a02c68168368804b099405590f50aa600848e6862505a6328c0ec804503fe35f406680d101aa188c133801f123a015401284d704ca099c05591cd01aa0334010862521ea0b4c02281ff03b2188c06885531946007c48e841509ee06dc688800f1afa157c02a80250a7e00cc1fa8c530d0218640628b1b0fe202c47738f431e7e33dc7a440b18cca223c5ce8a288157033406880d500421894311826704ca02ac2f685e50bd602c420585c902420bb43418b6b034a04941da855f0b3a09f41e38b2f08de39c41058ea9046635c213ecb6b024a04740d2811306f64cec97e84d9164a0dbc2a28fef06da0da423c827d08060bbc44782f708de30b42d4940d17364424514446f9e12370c1198e92876b1a0c66d8973065e0da41608be6824303440588267065a09942e488eb0ffd02c617680ab01a21054010826504ce188c31280d5019a007c8c188350bd61794058837b0d062dac27081a5024217ec08e81250a7e0dbc02a83b50b3a124421284db1636223c3f88bd8816302ac068802104ca099c311862501aa033400f85ed07ea1864062832d11d61a141de805300aa009c0a280b1078e20e42b784d48163099c342805300aa008405585ed04ca188c31280d501a2033400f8027028a23ac19691830bd617941e4846f165e02c2237c11f08de1ccc0db468584ce0cb447584db0042099413386230c4a035406880cd0156007c8c184c701633b9c8018e5e803f00842f585e50bda003400a801d003e225c8ef8c9318a602c40e28683128a20dc342849088af1a144b640ab88ae015402980cd01aa008413388cb06f60bb4340891d015601f40db8125144e135442047e386f613cc62c87e2908300842de85f90afe155c00e922b00a6099c1e489f3077648141f38f3508f20cbc1608840944f03541bd80cd00fa06dc0928267056213544f947e386f613cc0e282e9069a48a43f149f3804201fc915805301a20f241dd83e70a5a2cbc5fb8f072852370248ec37b0d02009c2fd8145036d02ae465837b08ae015402980cd01a2035401086250c46099c132801f0d02225c2df8c6101560d2e7578e5704163ce2055c01d0042099c06880cd08ae014c02a801f11961a0444b85bf192609946298625223a188c06a834b24ee155c9c4857f26f60ac448e80ab12d308341078e2c923b14d40bf83550a0623a65a7831f063627ca465c0d101aa115c02984af11d6099c19687fe916322c46a94145827a05141b44897810204f40a48368895f099462984ae9083223c5f84839836e232c66f8ce71016338a3ffcee11b1608cc72b475b822e233a257c0210c4a188c132907123be02c48c181c518ca20da22bc0211f7a099c22b800b006612bc340922b0ffe0cbc15584990eb51ffe26384db0fc11d6e8fb93130ffd1a061bd86250c46178c5e844af8042099499d91830b2a0354312862304ce0cb434084af262649bc3ad44af804248ac98e88350b7a0fc42fc85570afe1f8c14887e506f212bc81647e3859e31b41b2468191d6099c196802104ca4cec8c18fbd01a2188c38185e30e0e1bc441c8bc70a9a49bc1f8931305fe1a040d4837902221f8c1b148399daa3b843408c5b0466322a22bc02126763ef42ca80d101aa1894311826700ba011c021931324de1d6c1bd8cef0eca0cd434386890f22115c3ffccb109b23e44760820b1ce11fc6414872b19d608cc77944578d120dec99f833b056a0adc1b4816d0286136c4b48b1b1eb22fbc22b8bc48eb703441338265065a23ac2a68ed5162a2d8c5e58a2701e22e5a39bc60b14ed1c9644b802706e221fa374c5310a8d177e1bc81b68ab70b1c000899710723c2a163c7250e6e189a010c0d1058e00843a790070c4e0ab630386050e9e09946be826701aa011c4ba940100aa0f1c2ff8c91055a156c5f082c319a50ab639b88ed0bbe2d0a010c267055a008415f832e80430ab4010824704ca0b1c6be82671e7621a417784598566280a156c021058e099c156832d065e0b4437484591e1a32cc6ae83c709b1116613285c90dd200841638d7d08b20f1c20b8833240a3b5a374c267055a0cbc1238265058e35f4a3042ad804209941638d7d055a3c343748936855b099401082670b92105c41982b11cca3d7c13282c71afa082c75d41d783ae160c47681e6848f1c7c93f41278016005480881e881e307c43f84021848e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dac3e388710226069408e83e108f2105c1df85c90776156c2af8c8108b511e64e98ac115c22ba40e1849a87c3133c7c942c78e9e0c8c64882c70c4e1614392887f106e2204249401f84ce007c1b2836d0282071c312862305da099406880cd00a60154197838f19a6047416d891d18be1084636889707c2102c0868be687cf233c4ee43e18c4a0bb4915929913de04861e39312803f0b04312862305da099c13280d501a20334029805507ce17942f583e1078e007c196837b123a317c3418897081601f45f381b706d20b7c2ce8962803f0f1c98984bb0bd6015402980d10582189431182f700320bb4133826509a20c8c35191cb0b3a25cc1b4813d17ce2314285801f0242277200fcac5155a2b0c54e8677003d0f861f385eb0bca015402980cd01a2035415582c30582189431182f700320bb41338265079231d46be832d123a317c24c8683003a0efc44b887116d6343c1f081130abe11e422dc88f11322b0a1f3c2c305821894311805500a6033406880d5269e099c13280190a9e0f9c1e3931308b60cb41bd891d18be225c2de92990846210c44087e317cd116e26883d71252328c19184bb245643d416182c105ee24a442087f1036e0dc408988f9155a2b0c9c68a9c87cf099491590f52472153c15582c305821894311805500a6033406880d504ce00641e4845b065a247462f8499003a225c68783e708f2265e4478af088b7153c16182c100aa014c06680d505ee099c00c845b19220c8c3998887106a16f421187f106e2223c46c872d158525b65ce8a1b063628b2010cf7d13fe369200cc019253e0082283c1a90a0d25360d280810bf5251623a888e923317a42f186251142245437584e091f715fc33248198b7e4cf23e3c37b0bf6009c0db80eb05e91cc62de87308f8b153459e4731a4de108c34cc837036d13de1e3847a88df15fc23744618792221c29c8b4088470e8439844118d3235520c7c67f0a722ea200cc267003105be1838b60804b14c44df80251762287c04e8a7501f23802012c5310b9a009404e84291c022a5c07c8c2e82431a140c74025a56a009208dc3af2625009688d8a50803f46cc3e387c510321ecc08d80af17550066010816f0bd617942f680250e9e0064230801f1f7a245409083b586da0d940a0907324a10486012874f003200840b785eb0bca007c7de88a1122a238c2f6891905961964269860701aa034406688030e26144c2d48121124e105200fc02502de006401085eb0bca17b43a78411004a05bc00c8461003e00842f685e508460f1c45d805500a61d3c2f585cd0c46035406880cd05da245448c82cb08f6231c8e682d306d226fc31a86b90da21ffc1da84f721522ec227bc3b5063242a495a911b1489118613280210bd617940ed91df18a62284270401f804a00840b785ed0bca00642f5874f003e10461b2837905da187448a401f82de009400c80210822102c2f28423078e0154029874f04ca17ac31180d5019a0bb400f88a1123220b40ff847a88470bb4471401981a200620c7ca0b0eb62dca00cc3d7004a05bc01085ed00320354066818f0c4624a43a782651f7a1a8c2f284f72626048449486a90d4612ec269842306da0d9447d8cd28847105497a82f70646249c1b485a902da157c21384610846044c47c8b5b0f323afc0f88b12924f0d54816853089ef0094494802102de09942f68047238601746be86a909760bdc26984a7093e06dc1a184f706ca0c8ca4a879997621cb65b78899022a28fa342c115119d063e06680d5003205bc012805300aa0f1c26882ed07ae099401086231252314c2f6818f06da334c26f88c7027a24742058080831f24a435486a309760bdc3a78265004217ac2f682c1064607fc2ce839f12e61e641b488c7027a142c0db811311f22d6c25d818f1d7e19de0f88b0d1622028458744af8586187200cc021004a05bc2f585e50bda00640fac2c303ea187200cc74f003231d21d8c57f03ea0ec20c7cc21185e2e2c5b78b1d0cee063a0b7c0d102dd1026146930c8747328c289416f87ae05bc0108623004a0e8c2bf83b19946250a1d1c021004a1d3c342854f0c460354066872d02de0e8c02a805307620db41b28cd3118e19fc20443b18e5a009464880210e9e1a1491580d5019a05bc1d182f700a6099487a8323095e0ec43938ca30d5a210425d81b70fe2044c07488f917623afc924820b04f90fde20283f71b3923e646788991d7e27a40f88a0a87631cb402980d502de009419184af0556324401086850a9e188c06683a300aa099449484e10792221c41a83b111d701f40a28026876317340db87f1132e0d340748be7111e142c1d848cb976222664678a3e87632ec45c58b1d185e086c0c243a38582475c1d8416f8e5a015402980cd01aa00843118685247248ac2a780250e9e22ec0b783a30afe1fb4651883507760f2438985128747009445d80210d0a48e43a786af11fa1ccc33f84af07460b3c98643a38fca249a0b7d2392456153c465857f0fda0b2c0b7889924ee225c8eb816507461512465c6af0e6619fc4a6883981c20422396c0cd01aa0084342922b004a1d3c13290f510721c9c3968ca30afe1abc3568841036e4d0498981b7022612ec17b88cb278523a66cf82331ddd232ea0788cf27bd21061a183690286419241cc021019200943a780210c46) (ReplayFast.packedGroup 6 0x2b64a0241f1805a06aa0a5c265003e07c40a5929f1a5a0acc1238c0a8297015402980cd01aa07c4012801f05da133c1e3814a8ab7156c565831913c1156e18d831f139d052e1bd84d5201e1a24092917f105a06dc0a59412899f099422083c907ce35f43f043a38e1e2bc217fc13d1a0d07c60f8802504ce21a400c84bb0a6907c6012801f0032099c434818fa7223cd2078ca9f15822ba455780f113a5046e06890f5106635fc56089d306320b1a04ec03328c5009600c82ed003e1d3c301862703e217341338619004a0dec210867f0a72063c35c88fd0c6648ac16585a906aa40b45818ac714c202743f5402585da007c3a786030c4e07c4133802505fe133c33e8fdd20460b2c32c83a30bca124408d80d12676156c1b48927205a151a2adc3550b521c4c0e244cf803e0bb43a786030c4e07c401284d305fd0e8e38983a285ff1d3c00c82ed0c06189c35a88e30cf619f42de88351a1e156a0f8c8a50cf60562012c01904ce0094090ceeb158d009600f82ff024222ec3a7801905da180c313826704ca186426785e50bd6228448a8645059607c41b48379205a138435c80248c07181430388ed1165133e00c8267003e0bfc572812111760bb413281f106d20de426743a38cc20e8a267c0d501a2033402980550e62153217fc8bb0e9e0bb435989ab25221964313867b0fda20d49df42d399560b4a00fc4cf05fe007c3a582f700320bb413393490c060d8c669832f0d8e1a042108709200e1f8c2688125155621fc42f87d290ff0de4572852f029a2334419933b27e11f8e30183738032099c1b9460384ce007c3a582ed00361f8c301832c8fc7007c00d874b05da189c1eb86768fa72b1c5308afd036a2bc233bc6230bc61c0c65044cf84ce007c3a582ed099e0cbc196801b0c071a0431344cf85da1294669801b0e96517c44486270cf61e4217fc01f04ce0d8419784cf0d46007c1b08cd306f60bf400c82ed0d021aa417f874b1e3a189c83f91d1030214a457283eb1065133e00f836105da334c252c67f23362224376865d0efa2cda1d7c16911990d0e56d89d1157e296c9dc8ace83db133c563401f8686007c26d826501a207b41d784170b9210741338343065a0dec19782ab003e033406a82f7003212945928cf1084705b415643af8686007c26d826706860cb41bd81ed0bca006417685eb0d06138400f933b04ca460c3128623065e0aac160880f0b2a033406a84a5075e210c0c38996875f0b041aa88c509d6419c44791f701562b3a1a1c74f03da007c99d80d104ce09941a18417083a1724301852710850d0e21186a30e9e07b400f8595019a0354176826704ca188c2f5867706da0da4191837912e6472c494847b068623bc1d787f08cef108c13384bb003e033406a801909a619dc1c78355024a334a33bc2f706ca0c8c29acac713ba1a1455944238e9e07b400f933b01a2099c2118417083a14d429386038c4e401c97945358e9e0db4161928088471d3c176826704ca460c2f285eb18ea0b0c1da41ed803e4cec06680d101aa099c132801908460db41b482ab06f207b4196867709ae1a240928499266e24bc6be8a77085a210c98983ed0a6e0ff457241ed84ce108c1b4837906da0b0c959801f0b2a4cec06680d101aa4d3c17b801904ca1d3c19191cb0c0612ec35181ed0a6a08b43f188430a6e4c4c9c087d310a7222c57247d395e214dc31184eb292914d63a7826706d20de42ca933b019a034406a80190fe205341a185350fa64c4c1f682c709c20ff2301c74f01a2007c00c86028847033406880d5003e099c13280190cee108c197832d05560dec26c8125093206dc6be90f50dba48ac42944238cee108c35182670976007c2ca80cd01a2035417b801907ae1f8c15681a50dba050c25c84772472214e4198ae4855b0ab40db47e38d461d3c4ba84a70c4e24a40db8539108217e2211c6770d461d3c13393490976007c2ca933b019a034406a934f05ee00641768265058e1f4c98987e306f60c8c1b28141071e07b41b7811305b608b41f78c6d1066173421185031545108e46784228fc7007c3a787d32626006413382f704ca334c0f8c35503e11f4e0238975077248ac3134677803e0bdc13382650cee0cbc19682ab094a00642ad8b250032099c1328d7d189a0ab45b54677803e4cec06880190e9e180e30186768e4b13cc29646778c4e401c4ba93f1015620cc5664603803e0064311922b0762214c8fb855b81562b520f8caa115da180c0f844cf960627745808af127a62982252c8e70931108e4f189d5094a276a1f3c01910e10efe09e81b702260f9a1b9cac713ba2be45558af1057f070c45641f196062b1c5508af915662af43a081f106e50ab6089845a803f099c15f832f003e1d3c313801905da0afc669900704ce0d9478e836d02820de40e382f704ca4d3c06880cd00aa0ab40db85fb0792044c16d84bb26724c3463485c91066133a163c9d315c2045c26742bf84ce0bb400f82bf05860aac06a80cd00a60154163832d06f603441df8423082e1f4c16f88eb036d153e03e80268847099c196837b019a034406a82ed04ca33cc87a82df0aba06dc49781450846225c01344cf93a6233c560445b87ce2b1a1dfc01f048e099c00c82ed057e0b0c15580d5019a014c02a82c7065a034416082f704ca0f241cd8d7d0932)) (q (ReplayFast.packedGroup 6 0x654312926f09c213ac27783f71797226c5f84bc59212256429b480b8c36202a489c913240905ae0ca917d01c605ac20940e38062038a5d9c67f0f8d05a60ba8169036d2cb65968d7c9227500c3e08443122630625d5c72f18dd25be4b78b4e974f0a3c9dd845491ff23fc0134ab7863e0c1c55b4b9d8fc6009a5bec56f096a0f1c25c47e381ce1f8a251c4ad09460f222fac5f50bed275643a83c722fd05161bd8cf50f8e009c0db8c63028922666038ba7146a27545fd46cf860e2df2358c6cf0d62123444c43c3878639c25cdc2d321e90d9e19d816d06cd2e5e37c82c4971f380c731829b1e2d2e262bf85390dd617ca522ca4518552cc60fd847a8b8b171459845a989fa16a2551caa306322722598c9f706322cc22efd3ff0c6e03ae07580e70bbe0a2a507c2fb141d273e189830d139d2dce3a486ae8027004c29845c586260c3450e45c18b821712408c81107e52dc6510887296df1a9c354867f06f6525c4a184250a6621d487491f705ea154c96286c70cd92d8e3f792f308412d86a058a4c96b329dc0724b5589da11ca45fc5b5117d0ffe6cf83ff1ed92d267f18bc696872d349f9898a91cf239c8bf4b418f8203f47ed87c108d21d1c6004b33a52a47dc308875c96370c749db4b158dda289a589c42115ad2c4644487c308112c3e397875d110d2c36239888e961312fc5a44afb862628fa56dc37b0cfe14e2566c5f70e9217d43564a7594ea1722565c37b17992b168c988d2957f420c4474aad863e0c1c5b84a7d94fa274a550c67f10592a7651a8319174d1c5e2ae85550aca1c5a418c4d5201e20c48bf4a7b8f820c647ed4a799dd625aa53ad1930bb9296e64382ce948b293425f8c34805f00b40178d489483266c5f6844b1801289e393871d0d5928964aa841c9447172420b4a1b95922c144ef89d515f5257e20b895f08391f4e3e98b59060e28fa3faca7b0fea2a4a204c749081128262ab85f2940f112c5c449ff8fda10524f9c88d087913e627c84ef08291b960dd80f90a3a1b9237ac5a5180517d62bf86f50a7217d24f7d06705a5278e5fa85a517e525d65208c3112ea2eca4edcb9f17ea28bc5f789d58e8a23724e8c3550a4e41924bac8dd184525c6007908e9247006c49546cda14a1b3200fc74f06f61c4433f84210646007c2b34765835a1d9424846cd832a00cc02b87fd0d9a4cda0b1c01502c502562b9809483470a940d148c38886230a46ec31d11b9117622e93ca885b1c7c21648e58032248a182c74506091f9e31b88e489230bb4248404f809e1f9a4b1c5e90bc60bb42b442d383de0b4a4a8c01904d124762949190905b06344164805a73e2012235c2ed0b3642f422e846b092105de21d8d7c82d705dc0b58590922b1df42ce4913898a304228cc519152d23e628f8a8c91cf403c0fd939a91a70fd448941d183a231fa1efc9550a6e190c1ef85689137234c4a8889a91a73e3c7ca848d1c1d22b66fb847f1e6504ee09d8b5906122ed2412c825237d22ae67f8416914b1f941674301a04e0c0244fc89f143e0c4c599489f861a0c644fd43f787ee008244cc4831f1911761e3845c90ff331c18c831f178121de6018bf9174a237451948358c824d94490481998522f0a3fec18d113d1e965ff87a51709101679b84051b15020e04187fd13f60be450547fd86060c3c59547eb94a20c0c5bc47e381d606da180ca1d0602281a3e9c319060228223c8c74f0d5d05be0b78a248a3f146c28f8c2e8f1f45cc5c7454b94a2287c50a86bd0e82152a166c741222a0b32398cbf71f1d14062138500880310043c7471b80f608c2367cf9b21621ac22d4c37109d5151633e8b5e899f4dfc4f093b7159513262f4874b0f2219343fe44bd92e20712216c1d90e4e1a0c1624409914231d437581c487cf01f41f643b5809a410a0a1c33d0556115208dc14302350dce1b6871b06c9099e1b68365261a0b6c1c7426595e227742648ad4820b071c066805300aa234a081c103020a009a0a5c7450e822c2208dc1a910ee050463540f18ce61d141c1924f0979009603481ea803f14e42bf86eb0bf1006600c82670236156c012801f04ca280c38980f102960dcc3278a7706950dce06680d101aa009400c826706da0d941c78125023a0f9c21191411155052e00c82670236156c0a540f1804a280c068801904ce046c2ad801f05da09941b9874b01e21a0431385f114ee0494458824907ce0b1c203893081e3156c8e580f1116209242038405122e1c1c4984373803e00945018713019a034406a801904ce046c2ad826506da0d940a0838f066a0dcc09283e7058e22bc311842d06950dce501855b23960d2a08dc373003e009426787130e9e099c068933b0b2a102433f86af02360ed43139007082e151420e411b803e1d3c33f86b509761abc00c82ed04ce09942d48627200e181c9f8811a8b531a0491c85390afe48ac2b4440981a2035426787130e9e099c132801908120ed41238627200e105c20e86af0a8b18141f987050a4e0db21dac74f05da099c1328819123217ac2f283b51229102626787130e9e0bb42048627200e25d49f88545106652222a2c8af1daa2b32204c819123248e41b683650812050436788fd087e1512267c74f2046079c459906886e7007c01288bb06e5052e9c88534804b009400c82670ab6052c00c801f004a) (q (ReplayFast.packedGroup 6 0x33406a805504d6097c23382c10556035c17f81b7005e12b42b7867d0756089c40b402f878e11f4233804700aa161412f80d705fe0a4c01787f106aa0dc483c888f082e20cc5f840d7a336222433d9097161d00be4df8047078e015423e825f08ce289c2c292830d1a0e6c17f836903a21fc41ea8331044a035c44788a1005e30ac3218569074e234c5f886e909ba062c11e8f9d0472369a11ec20b2786186c763418b935208f40c5886123a6393211ecea11d16186c74f418b90121edc0c5884d1ca1074600e88370fe2220403e841710662c345f8407997f212fc519402f91b22ac44eb8b2115dd007e00f80d103a1007e05883c7008e0bdc00f8019019a035402a826b047e188403c83b119a63fc414982c105560b0c23e825f0b7e00bc2f78408805f033406a8ff1003209ac23e825f126a06dc06285cd008e40fc96e85710aae00bc1dd895d21b6229c4478183151a3b0c8d78c26805f086451383f5047e1884346848f0cfa12b42b786ad111e018c03f82230e76105428483690a160544017823d15ee2b0c0c28aba805f00bc7378e4d1cf211943ce91d2805f00bc04787670eee37947818100847b08f43d487dd07062ebc19b8b8087630064135823f0c4219fc19183b1176624ec1f2c01904d60d941b98223024a1a0412f43b1803209ac16f820302360dca03cc0190bee2b343978b0f121219fc2de807920f20d5c669401f81620f1c17682730cee1d3c00f85eb0bca12bc63a401f808e09cc31180b10e9e0bb433b826912e206541e392392456007c1d88cd32116289c648846112c2176c21d83e504be41e46498355210614dc2824795805e11e43ca879b0f6e1da40488da101ba36122a0d3511cd911e601781e283db088c2fd41458c2a5002058c0b1065a0f1c023826b04e608fc06880cd01aa015431081ed08f2051420b854104be01fc83c85fb11fd150611f86210e5e1a043e381250a810516197832d04d608fc3108273028a0aac24c868104be046c03f903f0eba4efa23cc1ed016209ac11f862104e6015406a80cd01a20cb4023825312120b7c0db8479083a126e4ac82fe88f30b7c0db823f0c42046c17f42e1a4d210ea0f6c1ed016209cc02a80cd01a209ac197832d078e011c1cd82f705560b8424c868104be126c1ab90790eba20cc1dd8479240a46d4664811308d5126e13980cd04d60cb419782ab093208fc31080d505ee0bfc0db81130bf6126ca544681950e500224dc25f00fe2cbc3ae846b9fb6233c3e042e183da02c4135823f0c4209cc02a80d5019a034419683c7008e0bdc16f824b036e0e8423583a507ce0b84419884088d72cbc6ae83e1058d0b861f387c110662b9460194431ab907b6058826b04e60354066832f065a17dc09cc01b023724ac17182e1036e24d412f40b1823602c419782ab008e006402b8031032a0cb41e3846b165e3dea08dc01904d2182c058804700ae00c44b8832f065a0f1c17b82ab0236189c3a581390d02126c134824b14ca07b2340c4990a6e092c340484194ca2b9209cc11b048e0cbc155801904d2182c058804700ae00c40ca832d06aa210442982f5035a04e2429c2f704a20b7c125816d14ca2cbc44582c6908309a4092849904a2092c0b6868194ca214a08dc01904d2182c0ca82ed065a0f1c31286812456046c0e683691082176c827902d029a32e2420c32d00320bb434083690c4a0cbc15582690c161a2424c84e112e609444208a6882370cb400c82ed0d0248ac19782ab101e09a430580b1008e015c01890a312e206541e3839b05ee0d545f58997277e413c21d825f165e242416f816d0235265e1aa8beb047e0e94092849924de09440b6885b132e2fc47bd841111d24e424cbd4a31ef5216e6dc8e851c363ea477f885b1f8925568bc825e90ef006413483690c16265c313464f811608f2058c32f058602c400c82690c16193c02380570062428c0ca82ed065e0cb41e382f7055611ac597887706d2265c1238f1d0b0a10744aa83df111e166c8da89af8226232a4cbc60b05da18942f585e50d062b2c4b9917920c121de597801904d2011c02b803112e206541e3835510ee105c20e907916aa35744cb4877965e182c17686250bd617945f58acb20c20e7c239888f0ca328fc610875b176111ae00c82690c16193c1d2812509320944125846b02da33c2235c41d08d6151a058c32f058602c22edc5db245610ec9df40b1803209a40238057006225c419683c705ee194405889af09372cbc305849b0c4e0f8439d88768937182c176868106d214dc9159239209e4efc841825f087646ec93440b18ca20064134860b008e015c0188195065a0f1c1cd82f704a229a4484824b178a2f3c85e8b2f0876126c312892b0162176a5e7c019039a0e9443a85a90e3a1d2c3128805179e0fb41fb4651803209a43058047032a0cbc32889af17a206b41aa813984be41e409c8847045d2f46197832d05562dac1aa91b5048e413c5e6cbeb224126be196868919f1194600c82690c16011c02b8031214625c4197832d078e0e6c17b825112120b7c125836102da194485e8b2f0876046c24dc3e11aba11e208dc6252472046c29981b7111e06e43988bef145e126c5fa4651808e006402b8031078e0e9443a8bcd179e0f8432889ae979f2b94a228d5c82db05e40b681b6979b0064134860b12e2) (ReplayFast.packedGroup 6 0x20cc0c2849915ca148c532418581a2006444c82c70dea3a1c6dd82391f8d04be25d8cdc81e3028419682ab019a004c21c813900aa014c06a80d100320bdc135823f0c4205741ab81850976105c41981ab0a46126407881b7022604a67ed87c1104e300a078c89909760f941d0867101e22e7c5398ba1143a2e8c3c18b7e81e304a451b8a2f1462169407841298eb604bc09441ab881a2b920c2c01b01420cb415580cd002610e409c805500a6034400c82f722da06142918b2f0356142c20c90991fb61f0417a8113119d06ae068813900320334009843901420cb48b68b2f0982014c02a801b030a1b54135823f0c420b0414980d5018a0bdc0d581b705c617ec4ac80631b823a440f58fce835745b459784c10a4609ac11f8621077a324c03d85ad004e06ac1b884af0ca1061600c826b047e188419680d5019a034417b894d04be06dc484849b0832244c6ae84c1058d057611f8621066e0da417f822319ea06da09ac05300321a2409289d509321d540db94750b5104a65fe84431825028616080cd002610e409c805500a60354068801905ee04d4478835506c208fc310813d118e142c05084d10cfa1b9c04082190a461ab439d815d294e46ac293812907062efc5e185d3158d0576285815d1fb646ac6668b85030a30120aec50b0a4e04a41c18ac717762efc5c18bc321f619bc2fe41298fae1f643e58865025205741df8b9121f630ea1dfc5d30bfa1e3a0aecb9521f630fa094cafd21f62af2050c055026a0b0402980d101aa0064478823f0c42231c082811306c20d5419180cd002604e417b8837278e0dc423082190a46093c8bc892924be028429640b182ba46ac66640a181aa033408293c706e2015402980d1022600641de83f501423b34522896b01624ac2050c8c70a160064062812903560efc5d88b5b17762edc0508b82877f231c28583bf0e5a233c2348a51142a08e40c2412991b229144b5874725621f6c3eb87d90efe1f2c432852f0252070c5288a490ba645ca094c12914a2174c2a54129825212fc2458c391fbe30ca230c439082e20cc420815d9fb61f0403c88ce826b015400c801308c2076c135813509a219f49c9822323360da209ac461003209ac1278523043226fc19182c1019a004c21c813900aa014c06a80d105ee105c09a81b70fe220dc1b891790a1224a40ae84c1148a25ac46c83810fb21e9c2ea415d82ba2fc439580790f563b4c1058fcc82bb26fc29b83570af904d610c81db137e0bdc09a833f19260e8417f86c320fe142c2be815d177e2b1c5dd8d33175905761c087df0fb21e2c3ea87a70bb617540ae8a928bab1754461864f1511176e57e8aed22162af22becba507021e943eb40b181621f5c3e5852f08fe122c7dc452f971643ec61344af88d2437c7ea8e25090a3f2a234ce8d1bbe121474b4461819a01540688461034a0204234848785da15ba234c461034a0c8c16080cd0272014c06a80d10fe20dc420b846910661192234c0190a6e1bfc00d86f304d62c4c12f446180261184233c4d1244d11963588bf088c30344066805300aa04e406a81b7082e0b04230883305da0e84013837117e214bc358446181a204e406a8881106603440668139082e0b0406a8bf10a5e124c35843e5834a0bd4125902521e90f562218b448763135459784c1076106ae6e28dc3035636d2046c1eb011906ae6d6880b1ae10236016808d035615f47ec43b19f7e3a0c0f58db687371d14234433b8aba08f6845856a8273015402980d5019a034400c8013027209ac11f8621020a08f4127833b065e0ca41e4892902360d041b2433b803209ac127823f0c420b041b088c70bee4b744e883c91252520211ec139003209ac11f8621020a015402980d5019a034411e832d065e2534160836128d6231a11ec13900a6015400c826b047e188409e810501aa0334068823d0652137c4a688c7193a51aa11ec01302720064135823f0c4204141e484d10976044c02a805301aa033406883bd05ee0b041b08323118e17dc81f93c707ea102c8458371119601b675f94931c7639b4734806d1cd504e602a80d5019a0064009826b0272093c11e83c912521bc41a08368847b24d40db823f0c420cb467a811b04460da209cc01904d608fc310919300aa014c06a80cd01a20f2411e832d065e0aac09c8337847e18841b482ff069a06dc15cc72905be097a11ec01909a21a8c15c8923047a17da15cc32906da0d8c49586f128ea062a11ec32312460bfc42181b7106e1ba2058cde71c3a082c6ee402f96620ae200fc0ff01fa26f2009c013016200bc353801f028b09a4868827280f301e45f84013816200bc1e38047019a035402a823d0652004c0928875090e06dc1b883a116e1004e11e832900aa033401780b1078e011c00981d1028a119c4a181050bf62c5416f83e4802708f419480b100aa035406680d1005e007c02381d1028a119c009825f1766088c1b14013828a119c35386a105be166c85e81b708760e8403e85c10026431211ec2c3005d074600c826a805f007c05883c7250609cc05883c7144e11f40178329166e011c0668055261e074408282df07ca17ea0e8c3c70162289c23e802f06522cdc1b6418ba7660b6c19d81b681af186c73a402f878e02c400f928304e602c41918ff1078e289c23e801f0b0a4a0c02382f701a2)))) (q (q (ReplayFast.packedGroup 6 0x2b148bc833f049e24a43f880a705050a6e11f884306761ba429883eb03161cac5a4885a829b0c8c009805f003209ac066835505363fc49a1933b263a46940a6429b8026017c00c826b01a24cec8c9814d0a462b148bc824f20f224a420b8283969202ac2e894a6829b017c06680d100324cec19d870b07de20cc5728b4914c903c6191801300be006413580cd267603c400d874906ae1bc45f582c504bd03c62e682c105560c8c149801300be006413580d5019a03442ca933b05ee40fc2fb908b053626fc1b48331029a123c16384150b7a0b346499179049e06dc494811305b2464c86d84ad0d620a0c46580f105c63c8c7e281e51f6d0b8e1e28f9685b34c74055889b17b10b3612f884314c50b1e17b801306460aac160829b06d2017c00c85f7207e422c135840b0a6210ec63686d1263a093c49480ab17b24f0c5b087f501f2379214dc05f003217dc81f908b02d609ac06680d10b2a4cec1aa88c517d611dc12f8a8708fa151c25d816d022642bc465428397ae13345ed9119173105363f891f7029a464c374416b8aca28220a1d25b167904162818b4681c710745128531111e13d40db8b4705b6140a053ca25014d02c6358841500422fc2012c70b1449004e0128013101d01b674a8e2505363ca2009c02500261aa41e44025804a01b419780e301621d3c0a240e3802601b41978329026a19fc012819505da02c42b3862309c212ec071826923262cc493785eb10f1038e197832901c64bdc33f84e10c461d3c4b8819505da0bdc33b814322f209a41b2906112e631b42f584730a5a008435882c681c7188c3a7867f006232a4071805708f612441fc933680db00944b88195002601b4141832d13aa041413982690c160b340188ca902d645f442c835523150b361349193032a0b341fa8833248a062a166c269232625c40ca82cd102213b420e8ae514ea1032166c32d04d21a24092841715ca2dac125840c8317062c445410585060cb4012806d0d1225c40ca80b10c4613841349179020a06e60188ca90e2904160368283065a1a2405884e113aa00944b886250026188c27586c5205a14cc27786cd0d7213f42e682f7020a00841b4818303722fc45d28c03180a192416642ad88a25072141c06d004a3244139427990c626520c5c2791f32101c6d2402187ee0ffc01041058c4a188c196819505da17ac0c585e512a21a0c565919322f2041412882df05b207ec43b887902da1052082c25f0b3a1d92036c06d002613541e4406d804a0bb4058874f00da19dc0a2406d81621d3c0828323004a25c40ca8013077a0bdc1348145245648e48c9860b24de0f248459083125212ec16080e3032a45e403684110f323afc105827d0a6901b60368bf0820b00940828749028a062e2f68272820b0aac08241858b561e5c23c4105864604141608013004a09cc3a7897105ee0f241348c7f09761a8c30584150a661ac43cc415d988626c42258c1a827330e425f8a50820b0fd4012897106464f1c0ca82ed00260ef417b82c101621d3c1e484bb0d4604141aa816d0a4e09a40a28beb04a211cc205806d0f3104169458531020a3c7431385850c0e0f7a082c4e122f2210a058c02504e50286019817302ce1762012c0130032033406a805300aa04e40508025065e0ca4176810502ba09ac8c980b1036e0b7c16d825f0ad60614394945506ca0d8c294907e830b31b404683eb0e5203920aec019019a0354029805501420094197832905da041433f813901a210740ae89590de614aca3a818b06c5057609c80d1083a00941978019019a0354029805501420ca4176810502ba09ac1b982b92619057616d8367036d041603f8523176502361a682830a9d0096050805500a603540668105065a009409289d505da06dc1b8854e804b0414050813900aa014c06a80cd01a2006400982f704d608fc8c98621165e00942ee80b1036e044c156846b14c9009608284d507ea04e40508105003209ac597823f0c420cb4160829300aa014c06a80cd01a203140ae8357003641e412f8d5d12120b7c50d8959036e06141d0808d092616940128af482bb0064135823f0c420cb416082ab01aa033406882f702ba0d5446390791aba108a163cbef145e1d6c5cf41ed984a290c3ad8bb4811b3c247498dc31c4601a40ab808c820b028409c8013020a13441e441ab8cfa006c3a488a90389041600c826b047e18848c983230582015402980d5019a034416381ed06aa0414463852720f220dc0d542c7847e18842ee80b1067606dc41b83ee83db0064135832300aa014c06a80cd01a20f2435586a3083a07b400d895883db08fc31088eb06d2249c3f8824f0f1906ae19d83f2830b37047dd8fcf080e0612012c1850f56009424084831c4d00967828dbf004a3f2a0c2cdc11d223c1c0128fce825f1fe454640f1985e309c28b8a8c81630e841f340a18272015406680d10032004c050832f06520bb413580b101e204bc09ac4d122d904be33f80cd0872034400c82f723364ce43078833005e2fc41638b3d049e2d0453240f18cfe12ec8cd40b186e60d940f6894c81430334009813900aa03540688019018a0bdc14982ab01420cb407888f106c208fc09a8621020a0b7c2fd80630762041408980d1019a10e400c8417016103c6050832d055604e4068801900260bdc078812f0c1e) (ReplayFast.packedGroup 6 0xe667c783991f351436395850d0a362a422eac9671785143e54b850f1521174647c8bf081db03b453f45c7952625fc2258a888b5b1c9c3978733097903ae075828c8b53464c7f883828b4712047c2414d829a2cf22c6cb47161227ea0a6c14d16990ee60928689077245fa2beca8d010a2692284c00f003a4b340f4439f873e14222b3c6631b55153e93491bb20f1152e4cd8085150514d634a86971b9d14be6478c048a532e1c97c85688a4b01dc31c444f889e261228bc00f2651140e250853289fb288c49b44eba1061c3a270c6ed0a2513361eb8918898b0bb4302860712c913063a782ed0cae19743be8626884705b429b4347868e108a25fc2ed0c062b720f1c5b503c512c61a781e4895f06b44a6449b8dbe27dc18a8a36892720ec35f448f837a25e20f2c1e512dd1226a278f3a88fb3dbc0414479924a3cd20f1c57b203e078a239ca59147e0c7c5da427984f22e92235d46d17b111a65a784cb13f5119679d8dbd1e6105be3f5816e88c31184045808912f9118654080851331108e2e386d2876b0b4c1da4419a89a36521d8d3cb076110161eb846e85870b0c78943ff97d207121fbc753200d0fae5c481c483f307e408243e5871a314c0e243e19c82356c11b8e8e87bf22540134227844e097a1dfc319158d0ee62d481b687672adc4f0830913950ec66bf83b325fa165c17943838c2a0e0a1d6c31f17c90e0e060825e86cf2ab451f434d849604141a7906a8403092c1004343838a1544345433f8016208a19bc10504e602d412f4329a32609b20bdc17b006f0f5c01b40d3871a0e2c62991ff279a3fb40e282eb125d032e3f18290806f00dc64b81090196034c07042f5988a131461c417782ee42f20b0c5d30e7e0582171c2631af90b7e4ab8d9885b7148c49b42d98c363d5a166c16b24a10b1e12793ea85873d3c14e8e5c85831f0c13642b9855643a2134c26905f60c4c50242af8dbe28b418a89f4855721d47f884b1096616649ab429b8dbe278418a89c884cf1d44133427186260bec4e5426b816a4e2a134cb27060e27d2133c74f04e508963f1828e83db273c55141e58dbe0c5450741d1880a3cc20a6c4511315004e9a78012828722ac19a411ba32609c2009c01306fa04160e88268805f19fc01740a7814e122481d40a7a082384204ed0790875004e053880f014e0cbc196801300be006413580d5019a03442ca933b013a006c26d84c702360b040a18689024a45b425a81b7020a10ec27d84770aca256486241438032050c00d8b3321d20d5c8c5414387c2464c0558bd9111e3dec24985251691046e009805f065e006c196801904d60354066811a813b029c197832d0026017c00c80d5019a0bdc04e8c4d029a050c0f28125096a06dc3aa85a883cb011c02e8033029a313402f801904d60334068859526762c948fb8b3321d2157c81f825f210645e483c888f00c20d5439d81ed12ea079411285a31b8633047e9422597aa2e6446e8a2883cb520c1a141438026029c26d4105829a313402f801904d6033499d931d279615742c68fe481e304948bf81b708ee038e27884fb08290276009805f003209ac8c980a7065e0cb406a80cd01a2165426d84c722da02ac5ec809d05820f8400c888f1ef6420c2498b490c7a23144af8804813b0cbc196805f003209ac066859526763ef40b59083111e00cc15792e7013a33d41aa8bcc814f004c02f801904d60334068859526763ef405386a701c60ca48a080f1029a250c21281050aa615740fd866d04be1b1c1174105808e0ee498e812516de10ea078c6a90d4e03c4350919322da02ac9198bd9075a041432b865d005f1f0c017410590361744385836c81e315fc56d8b110c39038e16180a68163107420b84f30fdd029e0098595014e4504194805f003209ac06680d126763ef407880b101c6011c0a68b370d821b0c36286c708ee0a3c117906104be23cc1dc82df267221ca071d19301c604149f888331692093c42041058cfe2cdc4ac86c10d8a2f7c23b846481c71d2442f8b63082d02c607880130b2a029c8a0832900be006413580d5019a034499d80e3029a04141b6837322f2049416d92fb12522ccc5aa80b0820b0ca412f82df06e5038e8a080192326041456280e316920dcc16d814281c7107420b895f258e45fc29384d301c504161b982b904cd03c605383290cfe004c02f801904d6035406680f1020a24ac0a6ca87137504163a4867f2336134c092917f036e20d42d4825305e903c60098595014e4504194805f01aa033400c85f706da0dcc462812505b6124c26980b1911e0412053c3230026017c00c826b019a4cec053801b0e9202c46248ff112aa0712058c0a706ae004c02f801b01e2006413580cd01a2165499d919301622b148bc90791252105c0558bc681631d24160832304be011448482c512b21b143f784eb0161029e07882ab0646004c02f801904d60354066859526763ef40a68369014e31247f881e508760b348bc833f044a1fc40db8585100612b440b41e5814e03c40a6836906620b0415583230526004c02f801904d6035406680d126760bdc94a89bb0536123c8bc833f125206dc08984ad111e2bc45ec88cb05063e0c7bc81e51e350a0e1e28da71cea08e47ce40a781e205341b482c10646004c02f801904d6035406680d10b2a4cec8c9829b0a46)) (q (ReplayFast.packedGroup 6 0xfd43bc8485077e0e642fe8a1f011e03743d2861b177205fc70640dd82fe3852047c0f50ace03ec04787610f6e037411b8f1f20a23e822fec019063228545238a511492293487185fc890b3e0424289059dde08dc6cf44859f063de4578803b090a382a330c019100e46ac7c041498316107453e880714ca00ec17f88c71929025e01380d1019a006494f85f702d6025c379840b02920e6651f8319176105261cc820f0a35023602a82ed00a6035406682f70866009c08281fb0032148c068947502920dac040808d0d9623f4330889e91ff0bb417b8749005e2c4c487808291f304944408a2091ef0adc962402f8cfe2dcc5af86570cba0f1c01741ab87ae0354066805300aa006400d865f03560cdc3a3802701c20b3c1ab8508912b1f2c44a85369087090c96293b48e531c145b944f78e5213dc83b4747906e149210ac1c30e8e169c10a88428b7341dc4d58b12887f1c0421f9239245616e490c88e98afe23a428948f1a63a02aa475c03d063609e2474c5bb1235088e00e800d04461c5246ec4af17560bca465c78f059d230e33f8b728d93033436446bb838a144c89f86ba903f35fc6be881e81b712ec06d8b2e91330cbc44c419983320e12460c357065d22b620188a9898e501244cc403112f2cbc26a8f34912315742aa913f112101ce0398c930305222e1d8917e91131d3c41a46b98d722b7a3c1c91715161e0a43cc34f029d211642286970d2a3a7a43bd083072d1a6e34d8c0c90c737fc7138e230d66485a237c70108dd217e737847f1bb50e4e81591bb22e106461c9819090b73fc417048538842327a423c01900bd210e18c8384906b1abc31386790cf61242411c5bd18f9205e72b880f998a362a405d4451e69201e00c8a7a831b063417786370ad11b0e8bc86c28ff33b946c880690f7d0e8e49b83a28feb24dc9c8447d88fa100a1dfc3bf13b91fbe6a28d4d046a350a327c30f119d12f649b84bd1bed0c0e00c936d00322d8418194390c9e2d923f5cfeb1e6d1f7e1b888208fbb071416e8542868f093c1a346758e3e2dd2226cb3d089a2d3225eca5713650f361e68e7a880310046dd44998dfa1bc42f384bc88033a1c2008fc68903120433a407b8932049403d81b6868f0fe41a381c48fb30d7c08247d7a8a607123eac945059d1f2e29887790a6d1f1e4568f348f831acc5af866c8f7f3d346c881eb1cb910062008faa8c2f185c16747ab8fc60b3a223cacf15e6111c5754781926e01662c4820d041e016204ec09d0b511b5e36b900e8c1f1bf4378892b04a6183a2d6ce631b2a3d7c2008f44868b25749dd8c4e8313154c0c4407b80f60d1494482248af316b425c45758aea3e7c2bc8f9c8aeb15cc2ba8fa08ee31dc43c047a59b4e3fec11b8ef48f3b082476243e789ea0f9a3cdc229045600544234799a1d2097c1c193f48f2f1c9c38e8b888f071e0c48b47918d2e3f423c7c38902090f5659e83d51699145657e851515c91e365bb864f888e2db22c4cf0d0b1232fa2ebc5d70c9d16262c48f0c8d6f2b9435b8afe8f073a641048ed8838306643c181c11329123e0dd848e87031efc1c0478b8b2e0eea3c1c199143d064e0c980c68eef181c22b4767882a23da1bcc379100d1d961eb8c768eb70f5c25e449787ae25c424b47338712004a343c8e91cd90d0e213834280c31a1c030472d92ee26e2395c7710e56377206ecef101ba3b72241c4831e651cae14b8e4e840f0b4c103471b940e2e422cec71f0b391a6635e93d084630b940db407784621c6c03b8698821b26942228c0c81bf04348ea80de84af095c48f46ff91421e4228dc51b1f2d1a161068e868c071d0c39f8a9a88233baca4643fb8a9a1044301820f07f5180e2a684110897083c7bf43a7874e27ca083c1070d09101e39f844a86470c8c55044018472100204ac4070129089e2dd8602817302e4113425b8b86096a37ac1db12811bce00a88968dd30ef44a7462b87ea18aa342c67f1751162e0ee89048897112c2c5450f86061a121d4c50f1519043e08789a48177185432583a901751b463879491041a3afa366caff07230e444c245db834a06b42ed46c3858e071206fc0df09711b0680784d48d7f12bc17845158a2a298235cc08713050b8617083828d471a8c57246ad801a460a355d41308e211dc24c825106e1096e12d938a8d4f095413746a3930a114457f446988d22d1a2d6c71f0b591a2e1e4804721451a0ea0c941b0d2a1a5c7e44671855a2092283cf5d1ea61a447ad45018fc60a2209fc13f010112362af85070a01114e2298b38890319c424684811c3102fe21d8d7d017d19de99f81828ceb19c47db84851c3519c670f8fb909063f12337c17102ca0cd2331c00f26c102ee05d843c8ca319d408a85e088a72d34229898a86f30de4144439f87420e7a325c027017630f2321c597226914361c7823082cf059c19f412f8a1a04ba05fc439086e02fca3c42ad855a2902221c9791472112c52642ad855a268c22189ac8c73057432591948c1f183c0e240bb8176230230bc7e3092d1676390859c82e7427494c416782e6059c0db460f85a6185a301c6ef0c7a30da2edc0810add080e7f8820315950fee7b983fb1b4d0d260db83490449168e4f790428733168c7394397872e0e622d1d3a91cf1146e7c484811f3d0e5e1cb85a3072e3e52097c12f0e55) (q (ReplayFast.packedGroup 6 0x33400c807b011a137c31a80dd00ed02363888a0a80ef0bdc1bb875105262bec501807b05da17fc34f80af011a157c2b28557031a01dc3c08270815f0c4c149837705ee0d4c39c881b036e03d405780fa81eb0bdc1388837045a1e02046c29305ee08947b78271197a1e0203dc5ff0d5e137c33c895d215d01e617b803900361d442ff805500a609841bb80d5019a01ec51f808d06b620e403c91e903d231cc368855712b901e606a80d10036098401c805505ee1d442ff808d069e03d4066837706b620e403d8149027e472c168807882931d441bb88b30c62185a09fc2b71ede32f407dc78113b903d602a80cd01aa006c1bb8039011a0d6c41c835d00f628fc17682f70ea217fc029826100324a7c81f816b21ea257406e86b318ba1fb41cf92b50a621e0a06ec6d10d3e31e2046c9fb00f70bb400d80390ea20bdc02a805301a209841bb80d5019a0064183807914062cac55586310e2219fc05783c718f201ec046407985da006c01c875100aa014c068826106ee033400c835d069e0d6c06986310cfe0c8c63c8895031610746028ae5162e300403c8b8481a72de45598b77161601e45a940b98a82083c32340af8cfe1bdc1a083391145023600c878114ca51d421e83d480f710cc0138631082e10742e487050f960d44318867f0866210a01cc0d100360ddc06a80cd00aa037401c835d06be280c14d81e503a60d4c1308377003201ec18a89e513fa27c430087430b4a086c04687230f621eb43cf88550426187c11c8d8101a635d2046c2f703de08246bf8e871c8e172440e879b079a27e203dc3770032294c4f68b4f138628640f08137043602340f7820d1d0e391c2e4881d147a0f3403d879a811b086c0f082f70e461ec43d7879f0f4e1f34109823b0666186c13a872a8073037400d826100a6015400c803914a627b44f08a5500f2286425880d5019a0ddc176801914a609844f680d113c2295403c8a190e7206dc089860106ea1cfc2e9834f14062d3c2fd81e111060d444e181d3011a02bc106861f05ae357c6f0885d048205540a9819a815f02bc10c823b0e320912057d0dd01021de451e83cb149602bc3da90e6811b278452a801914a6174c51b85f7268d01e639f80b880730374528873d062a037400d8261003200e41a78351053627944fe8521136a18042d2861f10ae21942b08a3e80731cf417680dd003609841bb82f701aa03340298055003203d41ad8079076629844e689c713be04fc35e86010b4a009c01c808d13b219cc8e4887d037e28fa046c01b04c20ddc17b80d508820f1c046407986120bb4068801b04c20ddc17b80d5019a014c02a801900f227ac4e08a17141a086c88f88db027e1f4451d87a90242175c51a40798e7a006c13085d30b4a01e44f389b70c02187c42b88650ac2284a03cc0390036098403c89e881eb0c5400c829b13ca27f44f885a5007201e62e987430c021af403c868f0ab1037618f86df00360d74622801900aa014c06680d501a20bdc00d837704c2037407d835d05da0c1c0a48b010e7e0bb40dd82f70ba61b941b380f506620ddc09f816e81eb174c39f8151152a03d487e808b163105be1988121181e236c58f414986622c145918c4716f6447c10d813f0fa21ea43d985d7224a301c0908c1c81f71b7c07d801a82432074090413f803a09fc08e9163105a1c7c2d14121804e192c1ee84af0be1037600d80dd0dbe0d3c1ad8a7081f70d3c5c940dd80361b7c06e835b14c1037636f835d04c20d6c06e40f58c02174c0cb40dd80322a6453389c50c0602e610d86bd0ba61564107820d04761c64391409785022204355408f9102504a046d3830dad006e00d887e80f31af43a191c910aa21f430f86930dc1006e17b80d5019a014c00c82ed07ae041403c8749005e17fc0418159003619e447f81ab066e1f8c249829080f30bb4082808f049e02341eb805500a6034406a80cd0032025c06e80b90aa6157c1d3903f08ae11ec4ae83c714ba234c46c8a4500f2105c03f8027064603840b787d30ba606ba06ec05500a6033406a82ed011a0414047824f012e0f5c17b91e903d21acc2ab84d112ba03743a382b31edd037617b80270646038436887d28173015402980cd01aa0bb40468105011e093c04b83d705ee02e4013832301c21f8c167917912920da428986e714f2297205cc05500a6033406a82ed011a0414047824f012e0f5c17b80b911da1acc26887471ede11d415a90af0731025e08282ed01062ecc1118364811f0234176810507ae0bdc06880cd00320cdc2b586131166408c476861d0f0207b2046c2ed020a0f5c02a805305ee034406a80cd003251d4291808d024242cc04182051fe216a40b7855f0b3240fc3e98a650b120bfc403820f036e023c013856f06e20f8404b80e10f55025e1eb80d10596025c6ae80b10a25025e00c8a4508fe404a047c8370ef213449b9408d85da0064291810507ae0bdc06a80cd00a6015421981fb004e0234047809711f2275204bc05505da014c06a80cd05ee10cc013836511da0fa433f83bb05da0f5c02a80d1019a0f2435285c10de5023e17b82ed0032148c082808d06ca0a4c02a805301aa0334219802705a20344a3a86b311fa0f1c2689193012e052444a813d027e0dac5aa808f02fe0b3a047c0cd01a222540a8850b00c6006406281e90cc2) (ReplayFast.packedGroup 6 0xfe00d80d100320fd4a3781d0805f006c06880d5019a014c02a802f00f2153401780230036014c02a83bd007200fc22c8248807f033406a80d1018a116401f407983ba484403f8b9c807f077438988b10fc6009c031807f126200fc03c8e62807f00b411c80910ec21dac3ab885100f63ae47a0803f1e8901ee105901b1d6101de0828755068d0186130822a805f00bc01cc01b00464a7c01c8eaf0416395a01cc01b1e7100be068801b115e1164011801b0492015402980cd01aa034400d8023005e0a4c0ee83d70fc6009c01c806101d6177c81587f10c76037c1d1406181aa033400d83d700aa0344011802f0526014c0ee87e3004e00e40db8113126e221400c8d7f00c2274c57388d111aa2b8403d84bb00ee193c4d492c5051e2ae4560862904c218c454f8ae90c0216943a193550ce63ba475c8f5f10d647242da81f3203101ee00c8ae70036236416c8f5480c301ec01783c900aa077402980cd01aa006c1eb87e3004e4c0c0688023052600e40db8113126e12ec030828508b6023600c8261071a2e9a030c29301a21074864802303ba033402a805301aa006c1eb87e3004e00e404083e3044a15a419e859d00c204141a884bc80f70354066801b07ae01540688023005e0a4c02981dd0fc6009c01c81b7022624dc2ab82250b0a0f2425d80770ef21074382853106a2116a03bc33107ae0a4c49b80c513a622c43278ac106a229840e980f7023237ac45f8e04807307749f6807d267e155c46e402f818a034400d8023126e01540ee8053019a035495b87e3004e018c01c8d0d005d00e67af8d9703e23992017c02f1b2a07ac731402f916204640f880911c721dac4288094804700bc068805301aa47340ec801b019a015400c80231406137c01c8077113209841c690f505a6154c2af8599074e06240578c5312ba01ec25783490d7d01ee629893700f61c3c25e8aa880f707641af8351118e13cc2d14077804647340ec80d5019a014c02a81ff04c201dc0db813d0e720d8a03bc01b0402008c50180d10032473402981ff0b520814057893701aa03342af803912ba00bc0c4826100aa137c089887100ed00e602a80cd01aa473401184df140600bc068805328ea006c00c882f0072403c0ff8201040a3fc4130855f0b320624057893700f60dc48e681d901aa014c02a802708ee128c440407b89720aac08984bb00ef1c3c03b4039a39a076406a80cd00a601543f18027007208142af80ea80730354092808f13a9008e01791cd03b20354066805300aa00e4082802306ae0d8441c807b011a02ec3f1802701ba049404b89d481bb08142af80ca81770b3c80786ed172d0236159900f216501ee017801b112d008e02a8053005e00e41a6829301a203548e681d90036033400c80c505fe06dc0119023056e0b2c8698d01040a0b442fd8125023a018c9198937115e26a43ca8e568047035406691cd00aa014c017803903b20bfc0db8105069a006c0688023253e07a4159803b216622bc2a98557201e12bc08e895d09d6276c05d841d08ba20c49df407795ea275c4138ac28047035406691cd00aa014c017803903b20bfc0db8105069a0a4c0689475003601dc102836b0bf604941678063107205440628b2f09aa364c7aa8e5f1dce15dc011407781aa03348e6805500a600bc01c81d905fe06dc089834d0036034400c903f126e2b1c9c8814b2212277201cd1cd03b203540668261071a0d741a7835b239643d42d188390aa634041d081e90462232a017c0d100a60354a3a91cd03b2006c06680550032031403b808d005e472c87a8d7d05a219fc2198553074e04d4013806303d204141f280af0ea200e4318893706b60d141ae82b7059629843e588af13521e543af402f811a015406880d500360334125802f23d24a7c7fc82b3007642cc807843309d63384578402f849603540688261011a01dc02a805328ea47340ec801b019a006401785530b3207ec1d380af126e01ec17f8aab036e037435984d109c620ec16740dd805e166c1e480d5019a4734068826100aa014c0ec9475005e166403d82ff036e006c12580190aa602341d380af126e07ec03b80c509a2144c45788370ff202c435b407b82b22d7c03d8b72815f16642ae860f207d00be12580d501a20984046807700aa014c8e681d90036033400c8205086600bc01382ff0de606dc08980af0aaa03742fb90210ef2102c35984bb0ffe3cdc4ee8af1119e175206ec937166a2aaa057c063003203142b483e90b7a0f8c49b86b7115e1efa046c05500a6034406a9475239a076400d80cd0032157c2b2855721ea08144798261049610cc14382ff02d634b427f86f306d624dc36583650cb2041c33a8b55115e107457240799cca354c72c8e5b0c36332a03bc07704960354149803900a651d48e680cd00aa023458980790e92157c5de8204811b006402a80cd01aa034400d8293007201dc1258a03239a1c9c38e88fd0dda2e242ff84df06ca24dc19e877112962e3c57c89dd15e2186c15f8ac880f30764589874905fe4c341b580ea80ef0a4c082803980a651d48e681ef04c21d4487a8c730b7220042a984e10cd9006e02982f700360ddc13080390ea201e4149807728ea43d463985b900f71384121407781a2006c03c829314062bec17d831305ee00e43a885ff00aa014c130837701aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc93a858123be000c0ed80d5267616541b7815f115901ce03980af049e0df42df8003267603542ca8beb0d8e1bf4649892b0d920cd4429893c80e702bc130837d00e641742df890b0006004c99d80d50b2a02ce0ed8c9306de219a057c5bf00064cf204dc353020901ce04d807306b24472039c09b23be02bc03986ef049e139459b8cce80e7026c0e385bf06c20d645f5890300e502be04d80b523be071c2df8c9306b206dc5f587470952093c495409b838e41742df890b015e0df405a85f71926026c0b5903f016605fc20582610876000c99d85950026024c98e84d317d6057c07880831e6102ce1be809b17ce071c001833520f902be00186ad0b7e134c04b81c7002a02cc091850c812f000c02e40958b8a0ac459f830081271ccc003c0af000e025c33e8019000620f45b080d101aa0f5c05d81a50246047ca15933b1f7a0dbc049841d082e02c406582610ea2172435785c10e520fcc3f38c6d012a20f427e86e915a9032e00c883d082e107408f81130cfa2d849b683030386032c35986b510421cec3e383850fb61dfc5ec8447050604c2065c1130976233a049c00707ae02ec09181a50226033406a80af012e19f4001801916c2032c069936d020a070c06d830309763b54049813081b7000c7de80190d6615142bf903f02d615a437a823c81a700643a88c790d5d032e1db88ef0a8a40fa05dc0d1012e001c00c8003107a1b2433e80030032165499d8fbd017612e453783b725de1574455903f0e920fac5b940bb81c611dc51088110abe15942ab88b3120e105a057c007012e19f400c8003107a0dec09282f11afe0ec4445864101de011468f80d5019a03c204bc0070006025c1d8916d0143000c26d4097800600648d1883d16c2034404b82610122472c18f834a812f00648d18b6126da21a475b81c3070a1f6c3bf8097022a131c09840978f1a2d92047c35b10f1001e0038003011e00645b0831926d9023e003800300322d8404783130fe5023e001801916c2001c047831f2345023e1ae826100322d841a7808f012b0c1c069408f89a61c42003c01900062d84003808f26da02540e184c321e21dfc3ed842b0032000c5b08007011e4db404a81c3098643c43bf87db0ef6204c08b8c1726620e7204ac0030032023c9b68b610386001c04a90f101271dfc3ed842b17c5001e0038bdc811f034400c800304c24a5441e808f01224cec04a84d3012502565b0846b0986001a049cf551b26397c79f83c115aa32b411991831dcd02460e58377000634b494f942b267615540a1408f84c21e3a046c79d1ce9020673685771efd01ee29785d080f300c4068949880d700c4a474067852a3c82025d0e90706012c3cc40658bd624542484063a17a0bba02ac0550d9e295202ac31f06122842029c273020a182c12f404f87ae0dba01fc3d7014100e642f8e70805f1a64214402b8412083c762402395ca26142228aec803710dc12d8438801325a41a54005834a06a449740038e6600e4068801b1b16034400d800319c2006c164801b00060f5c068802f00460354066805300aa00644578f3b1e223ce4757880f0ae6163c72b8a03204600ec1498f3d1bee00ac06c8009082e3cbc0358004801337dc06c8f3d0c5a076c03f9079004e0cc41b8884d1e661c3c3db809310c2173c32a4005852624cc00285b30b9e3cbc4968c08800b18b40ea80090f261ef48284003804600bc02a83bd00a6033406a80d1003600fc0ed804f00c6009c8b7806500ce001400188851e763abc164834b1e22035406683d706e23ccc3178f390b1e15cc66b80190a12277c5019023156a0cc41ab835505263cf408a82d516d22c1c53085b10b5e1b640dd9052809f22bc00c80c51e620b24027809108be1d8a027c3d703b622bc0158df701c20f7c573403f915e031401f8f311e763b8479c80950696213c3b48091005600ec6fb403f80d23b82017c0230036034406a80cd00a601541de802f078e00fc027807905920d2c15d8d8b1e623cec7708f391d5e3cd42ba8f3d012a163c348838680ef116449b404f805e006c01f83c70046014c02a807b00ee077406680d507ae1f8c013806301a2105c4578019018a013c1dd8113034a154c2ae855f010234b419c822b044a098414987bf056e1acc902812880f701540ee8053019a035400d83d7005e00fc0688417115e0f1c0118d7f074a013c2ed84a306720f5c06880d5019a006406280cb0a02155c31b82931a5a1acc23c89e30b59013e0ee81b70e72013a03bc02f007e034420b801b115e0f1c1d2875d1356481479a404f809e35fc3c582f2809f032c8f7855f0c7612d41dd403f807e00bc1e3802300a601541eb81dd019a03543f1802701a20064046807b0a4a417440686b304c210ec127804f125617dc1b280770a7e0da203dc0cd01a2077406a87e3004e023400c808100f60984047903f02d617dc3f281211afe0eea047c7c90e0e1d9a046c1dd0e720ce4040403fa53e00bc1e381dd0046006c06880d5019a014c02a80190b7a01e438987e3004e01f40db803f0ef2102c86e804f20421acc046833d011e0cdc34084a30fd61ffc578408f803209841a9838d207e1f5a046c01920421f8c03d808d12460ad40b5937501b63cd203dc7e300320cdc3408d7f01960a242ab88e4807f006c01f802f078e006441186b31015) (ReplayFast.packedGroup 6 0x17e42c0922b035600640ca926f023b464c821800881f71c942de91db003201ac39985f90b02019435983c90a6e05fc0bc852d09da223c0ca8971019249bc21883a502da08ac59782e905d61dcc0d182cf167626240448aa881bf23f412040c58c46006402f85e905da16f411888a10de21d6c26a83c9003216f4062819507e1031638386f10bd2006417685bd046222843ad82870522141498080a502e646ec04e864303da3fc4381878f008e47dc1d083c700660e5c5978135034501962bf812c80b7130417680c501be016c32b85e30dd6047202dc0df05da016c94888e3135619ec33e85e500ca01bc80a4065a77e052c478829e80b7037c176874f018a1a7c0ea80fb023a15fc2fc80311952124400c82ed00ca13dc02d40fb818a1a7c31980c881bf031406f874f0d420754354857f05da195c3be822c81bf07d4062c6230e9e06c43998834812b05a41b44081a76207ac869404f8e0207ac47d400785ee013c040800704c20254066800301a2071c062805d0086011c0d5838f038a1b744198ae501be1e02062c003267600d41a880b904521e04572409580064cec0688045023249b4a15814b01722102003c081009e098406282f7009e037c1308003267603341998007228e025206fc35b14050316001933b01a243d408c8216812b0204027800301a20bdc3c0826514ba134c1ad8d7f01bd020602782f706be098400c929f207e43d4004404f80064cec2ca80d105da071c00c82f701f6020494f809507f616f47f3804f193a17da04ac019012a17da040c08101f6104400180d1038e0bdc062942b01e203ac02186dd013e2442062c2f7010203ec06883270172025482a8154810303ec00180d1003203140a882f7008a50ac05c85c505260d540408a3306322a120aac01915390206040820f1cd9020620080810496483a07dc0fb10fd02060408dbb1e02125474340fb8822000c99d859501a20bb417b867f1126002c0198035118a03ec20e8417113e08e459a8155012620441d8888b068105560aa83db03f6251c140856881f70bdc00184110cfe224c01988c500164cec068801901f651d41a184150a8e16f40aa80e5204208fc87486b3093e0d16358814686870bdc001867f1126002ca3a8033118a102c45388bd01261b5c1a0c21501560a7e2358f7a81f7000c33f8893006a00cc068809f04924bec003840b01f508e66bf8f6f09a62e3210bc55d0e15085629386d709a5077e51f83d11519051e00181468387009c236883e828f006461581470386235c0ef41c3838628fa0efca3f17b2051ca0387db0f3e0dfc2d38215042e07bc0ef80130695068e6c98d4b1b86371c6b881a31b0d08de3f782370472375214ec29f09d20a7446f41079bd638046fe8d47020e37e217fc03321220bfc02b42498666092219ac70308090c8e94f8008811b0c8c4584009869600240464333866608241078ece86671a147174327864e08241078eda86470c8c104820f1ae90c9e74e820d1c690c8e6af820d1a9d02e605c88ae860706940f940eb87ae03aa08ec3d702390bfe1eb866e85fb0f5c35d42f187ae1b2216cc3d708dd0b5e1eb843e85ab0f5c47442d187ae16e2165c3d70d850b261eb87dc857f0f5c3ef42b187ae183a155c3d707fd0a561eb850085230f5c1a1428787ae2f4a0b3c3d702cd0a161eb83b885070f5c21140bb87ae02ea135c3d709c1028e1eb80a284bf0f5c1da425b87ae313a112c3d70449095e1eb87e282db0f5c0b6424587ae1e5a0b4c3d702d1090e1eb8acc84830f5c589423d87ae17d211dc3d7099108c61eb892a845b0f5c204422b87ae1fc2111c3d7075d086e1eb895884330f5c333421387ae319a105c3d7127108161eb8ad684070f5c4a1404d87ae0132100c3d7119907f61eb861c830f0f5c0c3400187ae00020f9c3d70bb107c61eb859083db0f5c2a841eb87ae144a0edc3d70a8507561eb853883a70f5c29941d187ae138a0e2c3d7093906fe1eb845483770f5c21341b787ae10920d7c3d707f106ae1eb833483530f5c17e41a787ae07120cdc3d7036d065e1298a7683270f5c547418d916a032a0c4c3a9235e0e54613416f959e2b447108ad282c700cc3fb415f838620520aacd7d28f203920a9c7270f75052e41e80191139052641291dd0ee1007e0a88149145e007c4fb414981ee03e459d414387ae127c31a413fa326041200dd1930b92006a09ec235247504ce1eb824b18a604141c5838d000a0ed2095c1bd02661e1c3c4877f0ede064c095413588c21ae45304129908a263c72f4121864e25ec396411d8afe238c3be8512823335f45ac4117808a4b9c00190a2822b1d3c86841078b6e07f43d1923481f72a1c3ae40f5879203c601a804727f603b6001805681d70cd4a1540e1a79a02ca06fc2711555008e35b8019004500160d3800481bb000c59940db87ae058a024c0490fd1034e024825680c3006403040cb83b2080a05dc503189d02ce1bb83e4815f239c6bf407381da106a030c06100e64b7437e86f10b7e324c001826b23be076c99d859501aa0b1c24c8acb0fe101ce39985bf00e601842f785810006477c82e86b3015e4cec2ca852301aa2fac059833906aa11f4454406180c2004c057c5bf0006098499e40618bee16fc057835300c102be2df80bb192602ba05dc00326762faa057c07320ba)) (q (ReplayFast.packedGroup 6 0x3448e381aa8293098c1a8881e825f024c22440ed8b8e03e4221404180820176076805c812f00d484d8045012d02263a6808904c21bc45cd408983b21d341368253008a04bc2f385ef03260224326412f84da4a7c128825304964884845838906be0474381835d0e0e08c41c582eb0336243405282ad022e19c45558021093638ca044c5990aba0ac2043c08701122982096cf351e620f1479c4121a72a042c6fb411d8bee19fc11e88c28223120c79b410382ca05c40cd40ff846e1fbc6f182331bd903ee06881f081df040c0c140e7834e0cf40df40a3844605d405140c3846a078a033c2a300cd02d620b88331505015e01a812700ad02a637e86f1040a046c17382530461029e2f681fc813f01840ca927281370ce414e40838c46189419a4063a01e0eec2cb806280db002c00a81f90ff9010e4b8805f09a248ca020c0410086059a035c9630e11016e176836502a64c32029c2eb033500760aa81bf003a030c12b401780da18dc15b933f0006005c3e4838b001e07ca00bc06d000609cc0828017056e026c305811d0d12226200bc2b703ba1c1437c87030136224403680830c6e4cfc376932123ba0d641a9817f0c6e0adc8ee8339267e18dc1468017003a0e4c81593210cd6160c0018053055612cc1d290c50c5610d4209812f00d60ab437140538006016ca3a80528137197403682b70c6e0774001809b23ba0d4c0968637056e1be4041806d0006026c146870323ba005c1a987050726052408e83c9110e401c20e885b04dd026e32e80830df21bb431b81dd08421294160406d8dda01b404d86f90842020c31b865d03ba1f0c3888104813701b40008703010618dc15b933f1fd24c848ee828d0672003c8f4809b0cc6027c9ca8e0e813f08046ae409b80da1c143818637056e0a3400791dd23d2020c815932110e60ce47f4933f014e522c04d82010819026e15b86370cc60a32036c083056e01b48ee8353098e0cac9fc406d810618dc15b933f0e0a1c0c04f809b023a0b7417482e702f2160c23a811105e201b40a48c5502c62c9423a85551e6a02a405a8a61159e2a9407f816e816b357419c92b9217e0e2c11240a98786368c7c78e0f0542055c535846314c1026e04f82b70c6e026c33587030292020c15b85530b0602d419c8353015209ca05ac6370cc60a3a054c609164a23c46ae8ad48137027c37c8637056e1bb4054809b0e5e0a3c00b80e702360bcc1c48b6a81530adc31b80b51132072c1a98224813f020c15b87050c6e1a2443a916d023a03bc49087c908ee4364217832f0761020e0d084db0c6e03ec37c8705034204840ee80830dda134c344811d0f8622340928019056e1aa404f888b116e0b4c07780a908ed068600180fa815302a486c41218cba136a083c2e704b903ee15d8083020e048438282b70e0601b41b18637051e039c0a4818b083a4cfc37c86ed05ee126c33f809f071603ea090c705056e1c0c03681070c6e0a3c00e8cb7057a052437c86ed03ba048411785550b860bf2090c363083a062c1c4893714c2274c55385151911041e08383530e061c140a4818b083a020c15b86f90dda18dc0ee83170cba04b4210410786a60ce438187050292062c20e806d056e09d432281a10d5224dc0908106834310740c58353067209d40908107118224da083ca6113a62a9c56080f707020aa2041c1a3056e47741a991d90c6e0a3400791e903421c0c19c8083126e1be4382801d06b20cc41c9902b1fd207744489395218a041a0d1c2b723ba0d4c8ec8637051a003c8f481a10e060ce40418937003a0d641988705072640ac7f486ed03d64e54933810681070adc8ee83530105068631b82b726424cfc381817f84020522035ca6115822b8c5538adf00d606d20bcc637056e19aa0a4c14906a61be40a241498c6e0adc0368517051d046e169904280db18dc1b08359051e005c653835f06b20af431b83610e0a19dc0d08cb7051e0074036926720f20a2c08e82e700a501b631b836106b20a3c1458017003a1be4376835f00da321416e82c90596014c02dc25500b61a9a036c3590c6e0d84147806d247a1c1420940c3849a08a2036c70508360d6431b83610e0a0a3c00791e90df20d7c0008637051e00740ee8891045e0ff418b893715c9016e30480c280031c0c32b865d02f20002008c2ed0ef9000632f86ed00da05c40b292150e92047421083590cba000433e801103a222840d685cb049a0712000c35f0dda1c1402d811d00da1d2433e891d0cbe091c2108001120610741f6400182ca05c433e811b08620004105411b81ca046a036c17f02923dec036865f023a091c1af81a3000609ca0d1c4530fe602dc638414980da197c08e867d0b1901b602d817f0dda080c3a4865f023a091c1ac842123ba19f41af806d11b229140418149227a1dc20a4d13d0832186c4a5406d86b247741af913d02923c9c036861b117221ea02dc35f00b60344139417f8dda195c32e81eb02f31f640b9c23f0c421f0a0aac24f279904b63e1877d04dd047637c86ed034d03ee12e825e80d72b0417c8aae80cb16f400c806524721ccc03580fb023a1acc1e4812d074a25c443b8b2f0e623cd45fa831f145d04b62de8019025904762de8019023a04b60ca83ee823b0f1c2de87330bf21604915913b023903ee29b80fb078e05e42de91db0e66) (q (ReplayFast.packedGroup 6 0x26ac476934117e2113407e830f020637da0efca330ff6300c18e81e3032e143c6bf8b6681f303e40ef41e3964a136479a41dd861a2aaa0edc2f514a104e609c8c2e8207040c00f41278ea6049a0ecc1d91cda3dfc399820f1e6107669a78f31012e3af41068f7e83ab376c2458e78810309142bf808083a71c0c0fe41d1859e0d3c8f741c59e6a37dc23f848b1ea105c6359868302e22d3a0d9c81b11c60b320b0c033067e017200ac015001a017209bc46500ea22ba088c293053503e69f180f901fa29b207bca3306260c1c59440a5822237da04ec443063e4652048c091163a0294578409181222a3404e8c2b02c230bc07b81370d7a074a0b0c35d013903de1a78b8a814b02442be8a8d013a269451f81c518560d7461781610ba6309c052840721b63032052c0a500f614dc2fb8dca813b02440858a3f151a2d1c07b838903a10246048898306b626246158afb03c20d441af8389134e0274166816b21da18c44c88989131a0a2c13b8e4a813b0e240ea409186be0d6c5a38af103c22bec048809d0365075636d93d8813b30ac480845117e21d441a8826d013a436c21d86150cfe0f6c0d388fd036e1b4a0e9c9a522b62bc204ec09d021d074657d8df6820f041c6bf41479136051a0e3c9fb060e2caa0e2c48f193506ce5018e5c82c73364082412f88760412093c2c70c4d03962888b4a815706cc20940a980160172048c32519a500e601c81da80fb0c7c79a4043877a017c1de873301ca3b5400c812f0086034405580a9083a105c1de80190e66039406a809701d6024403e84f5258e4bcc19b40a981560ef400c873301ca04bc7c080d101523b5406a81c5038e025c01a80eb2856058c0e8830104c22b94093890483a3062c1f38832838f0ef400c873301ca04bc0218ed4838b0ef499d40ab801e02aa072c0e5032e00240549023116502a61de84db015500e614480a9052900ae3e3802b00710676019921500b9066e1c193be83274d3c04b8f9f1e7a08347644185861619420b8c2c302e24cd20bac00f079105be1c5826e809f013c14e415587ea0294010404f809e0a8c0c2407b833601ea0a9c869065a3cd209ec0bb02ea018208ec0671e29046e0cf830281d315ec09e40df8e3a054a05dc0d1207101a62b68068815f03a40e24005833a0012054c01902a9027e193893080d3155c246406181a2084a007c06102364a7c0348013001201840018971078e05bc034800f253e041431f86250c46004c0228ca9013e037c0e380a9015e1352044c36d01120da2057c473008a07bc00189710c7e0bb494f81c115e204345d88c2d248e17942f587db015e064c3cf908b0422157c0f08735168d02a63128623015202ec08e8953082a23aa0e3cf310d0e156a0b7c061000601a4139411d8c4a188c0dd8477038e096a030c84700d209cc030810500264a7c08e82490706024a08ec06904e6004c94f800f008a045ca3a811d02de1c1c453903f2796422c10a8a5b06d905be08e806904e60744068804528ea045c99d8105047e1884009800f082a136c47e81d303aa05bc81f908a83ab01a4009800f11fa045c03081fb1186194c07291c5118a20120e9c481028d047603480132442422c08e84da83a30114a3a811700d2041411f8013253e003c0b2853b0152051a044c33d059d01a6399800f00d2017c00c826103a218c426b8d7f023243d4044903e83a301a402f826123960c8a034c32300d20e348e582c52116098c6254069801e01a431886c081531c3ca48820f249101a61918197008a0e2c0018213071a046c4b883c7253e003c05481af03964dd431882e509aa065c1c5838d00060bb4142806904a209b20e5c37905ce039a0c2c299054a375a0abc8b31111046e00182fe820306243c140a79bee029c107820d1ba5029e6f082091bd101a6131838d008a046c0ff90f505c616ec5e485532456419c27c8578809f385c79082970539010e2258828801f003c94f87330011003e381804f195207642bf80290032003c02191f0805305ac2fb903f13fd003e007804f008a017400692731952065c08b809703b2186400c862500be1ccc1de8029036a01942c380a7052610143468069030a3ce2034c20f00d203668938e1280d309f45784029809e32a40cb8068801f013c654819700d2013c022805d0052003c6548197022e025c2bf85bd0bf210b42f980c90c4a18cc05382b7052635547398ddb1c9a055c06c81cb02021dd43db8809017639bc317925504f6137419886d28397074c8544069882a072a027c097022e32a4022805d001a49cc38081d905ae0fd420581fd052602fc0cb804f0c32006402f87330c4a0b642f283bd078e1a34476858703a2355471d8e6d1cd239ac03485b7083e49ec1e941d1830a3dfc6d38f731dea3d9c11981d0809f1c040b58245009d074620f8aec830b083c2bb87ff0309072e176857f245617e416a9240838f13bc25080c8838b12b45ab923e836b06dc3f641b1871224da0bfc38911c2019c0bf8d62835702144ce85d31341021e0438987011626020d1c1ab00b9007e541810b003e37da0d0cb1b14aa0c44500419b8a3e14642e8418398ae3dba0bfc2991aa105e6418841682e3019c161416f8e9223d40d341678aa6157c33d87c082cb039404941638cfe1ff2086c10d17e10556305860926f1002e00a800b1056) (ReplayFast.packedGroup 6 0x7241a8819500c208a40d8939080d300640058f35005e211c07a805b00424e4423481050c1625c497b8069249a19a495e804e80b7008410e400b8042091c0178a0300b6002c3a9826303920d44313806101c2065c3c0400b908e0f1c09f802f0112100c005806d034a067c02d802f1406008400c819501f607ac49b406d8016006402d802f140600844b8819500ca0414390806903d609340b44069837224da005c0190382016c036800b21de1f6c3bf8089005e280c01082470976100c01f8a3302be04c4089806916ce0bcc125810480d324dc01880a280170224017800b080600fc0348c04801701b4044802f001606845a880890016016c0178a0300420064334809512e2041497b804f257a06e403b40958e420192005c021048e3c74005406d811200841238f1d03b2006413c806d00162f0a036c1d9003209e404484bb005e1b545e0940d103201b408a40898e9e019202dc847097600bc010805b0e9e17fc56e84c516060224563874103ba2be49c289dc8113008402d8add0c0a07648068023003207240ca80610e15016e01080190112016c3a981c907ee189c0ca80610c0a1c2a02dc0890042091c78e809500b6002e0d4852b0016135202dc019005e133c0e080890976016c036c8470042091c1e3806d00ba00c40bc841c812b211c1e3813e8113211c01081d9078e008c1fb813e80eb21c479a402f805e03141ad80c909760d841ad8019038200bc062809509aa35fc1e7805b958e2c045788b03248e1f6c4378649060a2aca017c02f06b602540658d7f018a21a2017c089012a032c6bf884706b6006401081d9007e00bc09e8d2d0aaa04140ca806519b21cec3858279146606643ed877f02be2d9a01fc3f501bd00be42380891e6a07641e380c506b6006401780f3007e04fc02d403f8066211c010801900ba00fc06d841c80b700f413c839b146500be1ad8019108e032c0448f3503820254010824703b20f1c6bf80c502121914017813f007a09e45198745030a2d9a017c84701960d6c0b18847019602546bf80891e6a0f1c0108247021200bc2aa80211e3a032c1aa800b03024c6c49b400b85da0084209841d00ea00c400581c307e500be3228095108e022479a8021048e032c1e387771afe03141ad801905da14a41b08355248247c4332857914de3104089802f0a1602ac97d402f8382016c3868115119e00bc52841158382287c5e0818516b504261ad82cf06aa47bc25c870f135d022600c82ed019612ec0ca80951afe0d6c06288690042042402e856f008e0222084c031006a205a077c021027a338206fc021003204dc98f88ae8197008406284d5165e091c79a809506b621a41aa827f05de032c5d88459056a23dc3ea40cb818a13545978f3501960c6452740cb818a1354597831b1e69031601084be812b031404a40c98ab6063a062c09700320d6c6548847032a0414128834d032e00841e381d9097e10f443f89370046107420b870b10620cea04acca9012e0d6c1a68021012a031404a8ca9012e0d3401087f51e690316206855a81333cd449b8870812b01143a782d08113091c25b40838042091a00ec339003901ee44d813a80d7008456e40698e96019600c80210289018e0108114808300cc02040518e6636ec6c8820f1ab2025c1068d6e809317dc010c84702ea003c03480190042012402f40218032017c399806b0d664a7c034801900a248e4010826307161a2c4b8806100ca1104031828d03ca013c3e24065803225c41fd8abf17e1018e345897126e900860348051245600840358733008e006409783bb1afe1ccc359819502a621a480a854d2889008631286230e66011c03480190b36422c02f8049165a02fc0bb802100c612ac4ad80e680930144032402185c6166c0248733211601ac0238069117a2cb405f817700a2128c03184ab14be0ad40648095044e00845e5406b8c4a188c399804705da01ac0f7859b1afa0b4449f81b5087614f2035c733008e4a7c03482ed01064a4447188870bca16f409781b30e660d6c29b807b0f0501a6023874b0de207b4381870700d600642f680c50bc617a41768623031a08ec0dd806907760e5c1708bf10fb20552013c02701320424044409986aa0264369405b80b6287c5e0940d0bc1016e467924b149d014631286230bda17ac0ba80510196073c171859b1fe2162c02d40cb80a218943118175019606bc2488597003225c407340cb82ea1ccc1e385e50bd60064176805103e6189431185ed0432079c06583ab0eb615a431e868b009e223c5a340cb82ea1ccc1e385e50bd60bb402881f30c4a188c2f6821903ce032c02785630fc1032e00c8175078e1a2a028c1750c4a188c2f580190e660f1c6968051035e06dc34582ce80a300642f585e50c461894028873305da05d41e388e3019634b42f6849103da23ec34582cf067a125a065c175078e34b43998d7f165e1f82028c1750c4a188c2f285ed0bd60bb439982e30b3601440658ff10ad2012406f858b00c63acc0fb81a5033e102c20783dd01de0da20fcc10f232a132c22141f5800609b20f9c733099a07f437f41f18d6630b20f5c7170e15077e453931c82db086c0b6853083ab21b47c8414b83aa39c2081c833178e004c419810300864fec45e82488207010c519801928ca2a140a580b7200218342c981df1166)))) (q (q (ReplayFast.packedGroup 6 0x1acc0c48087185901de033804f022a15fc332835b0a6206243998021207e1c44845878280cf0064010835d00e9013e0108075009e0d7400c404f808e00a4010806d21b640fc00793be80971c6c025401d84a6072a00cc00f0052006401081f4803300a40e987330d660074010929f02e2006403b80a50252042408e4019a53e0064125804721b610ec205907900421ccc03a835106a6040200cd29f03a61ccc359801d004205c40278aff01b6336400c404f809e4a7c0e9801d00f2034406080671c9a0a6473c40c1a53e00840278079008e102c06881d3003a1ccc0b886b3169e02940948cd90182436c30a807507160e3410781870a362d1a068c7330ffd013e94f804703a61ccc359801d004205c421d8099014a01dc0278129196a019c20a8eed0e0e034200ec01d01420a34144802102d60d4c03a404380421ccc2e68f35038a30ac9eb869b008500760108029022a01b439981211afe00742af811b0c2a4efa00ec0a1051e0d4c010903f0e6604846bf838b071a00740cd41218142065c1c681ca823700840b5874d035d046619d806c81bb074403a40d98ea21d92024c04708164d72023c00f008e0122044c2df0a6a307a043c5070f223f5c34a8fcc808f046c94f811900421ccc03a86b3008e014406e8089010e04a2023c1190e660084359807506be4a7c023868302520374043c1e106ba0362023c08715062ba404280468237432c1af81148233008446440818042020208ac02100e9044e0328074821f0f1c8c94073829e13c4039410d82d2032205ec10f021a00841fb8609201a0f2400580f1017a3cd4037855b1e6a00846ae813314b901be037928a817b0084806810d017a2cba087c02107ee004a086c02107ee40340b184d481db1ccc00540cf819e2b92001c00301d9042600181f8804f0bb401340578006015a04ec00301390246001809081570bb40554103800605ba043c003010d03de00181aa81eb000c19440f38006046a075c00304cd039e001813481c3000c47540df8006043206ec0030d45034e00180d281b7000c1c840d98006053206ac003088503460018638819f000c22740cd8006145a065c0030a9500f6001803c8193000c95f40b98006057205bc003055902be1768b7c814b000c5a140a38006171a050c00312e1026e001810e8133000c366409585da4e4a049c2ed1119023e00186da8113000c8c040778006465203ac00304e501b6001826c80d3000c137405f8006073202ec0031315012e0018992808f000c4cf40438006269201cc00312f100ae72b82a71e7900a6001805e803f008478e4007803e408c0034019853601d2003c263003e0e24003874b004200641ae8353002e1bb401488a3103e065411484d501320a6c5cd878080530084123838906be1d2c131801f0dda0d4c1ae800705da00840d481a701c2181c4b2802a803f0d74131801f0f1e00a426a8021048e2dca014c2630f1e280c1af802106a6001c3a580191fba207c0f28195024e00a200fc263003e00841a980070e9600641c5878f06be280c02f8971032a08a401c804f008500e60109007037e00e430381971afe4efa021c6b308d2218c6ae939480570794014c9370241007e1ae82630fb2042a003c74b004243443ec80ba80071ccc034800301a216547de80cd0086312402380f100ba00cc0368029000e007c45986b30b0a1abc5b98751009600ac2af934106e5012e082823f00320b3c0819287066e14ec7f882e505060d12015c10500560dcc1b284a7167a026c025402b8b8a03dc1c6818307622234073401f800e01b40348003008631242ca802b0002056432b801f0b8a03dc3e48182805701b40038bf10086011c02e803301e2000c03b808924c20bc405782b90055022603480030086312435a8751020a001c014806d0b2a022491980dd0a9e012a044c00318921ad43a88bf10b2a034404480af024a0c043f5408980060bc44398a2109f6040a03bc06d000e2fc4021804700ba00cc07880d5019a000c0a184d3094e0bc493080d9014a083c854400780ee010c001802901a2105ca4b841d00d23124066800721d24f2c25383d902d9001e02180030052034420e80f100d23124124834b000e1ca483d809280ef0344014841d082e010c07880690006035406686b3057e0ae4004402980d2000c0218c491f7a034400c800f0d6626ac5af8243005240fc0ef406d808603c40348003189200641fa806d001e090a036c0d10171010e021806d00063ef403489ab1166065c26990231afe0924049860d0c2223b4134834a80db05940ec406980d2000c454406980d2000c03b804300da35f4130887e80ef25b41ae82ae80db010c078800880d3000c0ec8093002a16547de806904c20464036800901aa024c0018a03006a03c4075856f02ca4ff406784fb011d01b603481d90006078c59284d900da0eb4515406d8126098408c804301e22972034c00300d221fc0f1406980d2028443f812c80d3076404980b7100601a4082919301e2000c4b6940501a2000c00c8ad905b60d2a034c1052326011c02e8033087608fc54380031f7a006400785f702d6229c3f68146805f196c7a6400b801600bc02d80690806211c0108069048e00bc00580f500b600643a981c9032a0a6c0f282cb00c205246814069908e002c07a805b0042006479a806904c6) (ReplayFast.packedGroup 6 0x105a002c005039e00dc00d4005806e001400dc01b017e014a00dc00d195200dc532805120461ccc01d802f0012002c419838d0716007464c801906b6032a002c24b0036314c002810500b6010c1c6802b0165007612882b304ae007201bc00f001a32a437d840c806b32d41ad8036806300c40a08071251500c605d81c901f5008e1ae80188023004400040198012008c016801905ee071c33f815a805b000c014402380321b7c4fd40198e66009a007c00f0051005600181d9002a003c0a5800d00c6017200ac0270006005400c86950d2e3e7a00cc20f1f2100560138003002a083c0ea4015800607c2009c013060e008a007d023001e4d3c0018193005a0054865808901ce0584013869303a90056016934f0006003c004800b006a07a42aa8a03001a025c0b080f1002a028405d834f071608bc0d1871500e6006403e8c8c801f003c001934f005a025c0b0802703aa083485a400f80064d3c0f840038006003c3998061078e002c8c980410062408c6968557008a105c20e809701421a7441886d100920d9c7984045806200d405440318016011401880f30142329c42c810c808b1ccc022800f00c201041e3800b2326000c00a8249008e01243c081eb00950106007817b00821072022cca900160f1c8c9800900060e340308015001e02c420e84170e660f1c41882c48007003c3998061078e134400a800b001203ac8c9805f00ca013c0018249008a32a40cb80b10481000e00480470006029c654813301fd013e043819c8007016400180fd06b6013a032c00900be03ac05090231406025c459835b04b60584368406381ae39da030c1d900a6043c005404d809a012201fc1390ba600fa026c04d0a3a015a025c061000637da003c0070095000e003800280c3001c04e405f800e024202ec0071855016e003810280b3001c06a4057800e02e2029c007016d013e00380a4809b001c0514049800e026a023c0070131010e0038258807f001c522403d800e500a016c007011d00960038c168047001c5294021800e293200fc0071419004e0038b7a8017001c036400980ea001e004874b000e0192004c00907120024131800b0052008401684170b921d4c0218737004e181430380ed017a00540508025233a004c1e3801f09aa055c06281d70f0203b49ca80a6803f00540148083005a008445d917f015e0ecc01a87808027098c0058029004200b420b85c90ea6010c39b8607017a0f249df805b01e221d402c83b28013004c076800b004200b420e84170a6213d401380ed00be002c00f82f710fe03143a7806302ae44f412f800880171ccc01f802d004207642cf8029017a0764013800b007a0c7c519400b805202f40ec802d004203140358a33002a067406f8a03058e002c011854901fd00fe02380bd007e07640678ad4808f00fc01181d8807f005401f804707de15546964047817a00a201fc029017a17743998029017a07640168021126e1e0439b806b00861d4c070402d8e66002c05d402b81a601340298206804f009c01481d9005600340048045007e00b405e8022805b00340ec8009008a00fc79d8f390c362bfa015c00d07ea3cec0048ca91b16107420b802b0df63b82015ce57005a076479c861b077a139c07480c31092212c14987a10eb2087c11f90f5022e161c6fb85ab0f7200aa01fc8170f9e1222013d29f1e76009c77081d9006a00a40f48ff923d23ce42b88f3d0c36011c09e800b007e02f406280ef1b1648ec58080231092168420e84170f42064410f8f33047e04140038b5c808f076494f8f3b1e72186c0138aff00ea33841c58060804f076401a8029027a362c94f8f3b00ae34b4501824f0aaa3ce430d804915fe01d4023807f06ba023c20b8027016901264578083001601ac05e80490196008a024c41712be01fc0578896808f33841a7822e80331cbc4d58095165d000600086b2802300441ae8046802312ec023835f000e0244555805d002229b404280f9025627ea00bc0bb00a1004600680010e92142c38486c501ca29b2000c04904d6197c000810b0e0a197432b8093002205cc02486a900d2006400b8353227a4f3402790cb016e062c2068771154d013e20e80cd019202aa024c0490e6626aa024c0490dda080a024c65d0cae197c3e0867f02ce422c89e8008808f1d2408940438042189a013c08b01ed0036007802900ee02ec033802102d6013c03c8125023e06b400c800d090e009c96e81190be5009e01a80210e6615fc019937500e90036033802102d6013c03c81250246047c0d280770032011c399800d044202042aa857f0b0231742519375004e05f4024807b008502060d681a500424b7463d85f280f301dc0b0804f00ce00840b5807700321ccc040887510e612d48698727253e229444780490a0a01e2040c04f010212ac033802102d601dc00c80470e664a7c08a806d0176028423b80e309f203040e882cf071a0e2c08340c1804205ac2bf80d90cc9020603380210052013c03b80190e66119c259916d21a64a7ca3b80dc80ef008400c835b00e9013e00c929f00ce00840b5811500ce013c010847100ee13541ad80910a62020401b80c08103020435840c18052019c03b8021009e04541ad8531008e08841e380f50a8d021e050835b233901de03b804f08e21ccc08a8067009e0d6c298839700f3)) (q (ReplayFast.packedGroup 3 0x343f0809f0022004c2e980230015004e01e8d7f0025002e00480550016076a008c00900221d442ff803e802b00b400489dd004e0c1c18f8ab30e222c02005c3210031001e00b8009010a002c00a801d000d005600a800b00ae02140de8151003e174c39f804d21f9007e00a800b010a06f40a88025015a031c3b68785009a4332005c009001e02140028151003e002a00ec031001e001400e401f8c2a01bc00ec3890119005e0428151002d0056004801d005202140a88389002a0d7400c800f006a00cc3fb817e803b408c3998005010a02340a880ba8027004c18f8309003d006e007809e800b32a40068005006e) (q (ReplayFast.packedGroup 2 0xc4c01c400180160044004800f000e0014005802705f60c4c0008a5506be270a000c009000a00a4001871100022842002c005001600841898026800b003c2e9800d000a006a008c315004d003e004800f0712002c0888026801f00241c4800b005a1c44138802680171ccc00a80090052000c013800f000a) (ReplayFast.packedGroup 0 0x1ccc01380010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34866 : (runProg 6 (evenMask 217) (s34866,get4 s34866 0) p34866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h48 h68 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34866 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z965 u84 84),(R Z4978 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1934,(R (R Z5811 u48 48) u112 112),Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z7114,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1265,(R Z5158 u106 106),Z1265,Z1265⟩,⟨Z2142,(R Z6159 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3056 127),Z7270,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,Z4480,Z484,Z484⟩,⟨(R u20 Z1399 20),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2342,(R (R (R Z6544 u34 34) u98 98) u104 104),Z2342,Z2342⟩,⟨Z3220,(R (R Z7471 u104 104) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u94 Z717 94),Z4766,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5656 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2574 113),(R Z6943 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3437,(R (R (R Z7752 u34 34) u98 98) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R Z5009 u76 76),Z1048,Z1048⟩,⟨Z1980,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1980,Z1980⟩,⟨(R Z2883 u24 24),Z7159,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z295,(R Z4066 u76 76),Z295,Z295⟩,⟨Z1302,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1302,Z1302⟩,⟨Z2218,Z6220,Z2218,Z2218⟩,⟨Z3101,Z7292,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4548,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1421,(R (R Z5499 u48 48) u112 112),Z1421,Z1421⟩,⟨(R Z2369 u48 48),Z6600,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3250 127),(R (R Z7596 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4875,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨(R u20 Z2656 20),(R (R Z6995 u34 34) u98 98),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3517,(R (R Z7768 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3793,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,(R (R Z5039 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2031,(R (R Z5869 u48 48) u112 112),Z2031,Z2031⟩,⟨(R u113 Z2958 113),Z7196,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4118 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1326 94),(R Z5364 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2250,Z6331,Z2250,Z2250⟩,⟨(R u127 Z3151 127),(R (R Z7357 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4634 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1482 94),Z5560,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6712,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7657 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4918 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1824,(R (R Z5748 u48 48) u112 112),Z1824,Z1824⟩,⟨(R u113 Z2738 113),Z7027,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R Z7826 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3842,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u88 Z1216 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2084,Z6072,Z2084,Z2084⟩,⟨Z3006,Z7234,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4354 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R Z5384 u86 86),Z1376,Z1376⟩,⟨Z2301,Z6459,Z2301,Z2301⟩,⟨(R Z3199 u30 30),(R (R Z7424 u34 34) u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),Z4690,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1545 94),Z5607,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2532 113),Z6915,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R (R (R Z7734 u34 34) u98 98) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4950 u76 76) u86 86),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1906,Z5780,Z1906,Z1906⟩,⟨Z2779,(R Z7050 u116 116),Z2779,Z2779⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z972 20),(R (R Z4984 u76 76) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1944,Z5815,Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R (R Z7129 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1282,(R (R Z5168 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2149,Z6184,Z2149,Z2149⟩,⟨(R u127 Z3063 127),(R Z7276 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4498 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5417 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2347,(R (R Z6552 u34 34) u98 98),Z2347,Z2347⟩,⟨Z3224,(R Z7480 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z728 15),(R Z4819 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5683 u48 48) u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2595 49),Z6969,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3455,(R (R (R Z7756 u34 34) u98 98) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z1070 u86 86),(R (R Z5014 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1989,(R Z5845 u106 106),Z1989,Z1989⟩,⟨Z2912,Z7173,Z2912,Z2912⟩⟩,⟨⟨(R Z299 u86 86),(R Z4074 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1311 u30 30),(R (R Z5333 u86 86) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2225,Z6248,Z2225,Z2225⟩,⟨Z3113,Z7302,Z3113,Z3113⟩⟩,⟨⟨(R Z586 u4 4),(R Z4596 u106 106),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5512,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2384,Z6628,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z7625,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4890 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,Z5723,Z1798,Z1798⟩,⟨(R u20 Z2667 20),(R (R Z6999 u34 34) u98 98),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3531,(R Z7799 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2037,Z5883,Z2037,Z2037⟩,⟨Z2977,Z7201,Z2977,Z2977⟩⟩,⟨⟨(R Z377 u24 24),Z4172,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1332 94),(R Z5370 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2257,(R (R Z6411 u34 34) u98 98),Z2257,Z2257⟩,⟨(R u127 Z3162 127),(R (R Z7361 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4652 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R (R Z5573 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R (R Z6891 u34 34) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7668 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4938 u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5758,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z7031 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R (R Z7831 u104 104) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5106,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2109,Z6083,Z2109,Z2109⟩,⟨(R Z3014 u106 106),(R (R Z7248 u34 34) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4400,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z5388 u86 86),Z1383,Z1383⟩,⟨Z2319,(R Z6467 u104 104),Z2319,Z2319⟩,⟨(R Z3203 u30 30),(R Z7431 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),Z4708,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5622,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2536 113),(R (R Z6922 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R (R Z7739 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1913,Z5787,Z1913,Z1913⟩,⟨Z2790,(R Z7065 u116 116),Z2790,Z2790⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R Z4990 u76 76),(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1970,(R (R Z5824 u48 48) u112 112),Z1970,Z1970⟩,⟨(R u127 Z2849 127),(R (R Z7133 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1287,(R (R Z5183 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2192,(R (R Z6195 u34 34) u98 98),Z2192,Z2192⟩,⟨Z3085,Z7283,Z3085,Z3085⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4520,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨Z2355,(R (R (R Z6559 u34 34) u98 98) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3235 63),(R (R Z7568 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4842 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5702 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6975 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R (R (R Z7760 u34 34) u98 98) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3746,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1075,(R Z5023 u76 76),Z1075,Z1075⟩,⟨Z2016,(R Z5850 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z7183,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4096 u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1318,(R (R Z5345 u86 86) u106 106),Z1318,Z1318⟩,⟨Z2236,Z6288,Z2236,Z2236⟩,⟨Z3120,Z7335,Z3120,Z3120⟩⟩,⟨⟨(R Z590 u4 4),Z4610,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6652 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),(R (R (R Z7645 u34 34) u98 98) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4900 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1809,Z1809⟩,⟨(R u49 Z2705 49),Z7007,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3539,Z7807,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2046,(R (R Z5915 u34 34) u98 98),Z2046,Z2046⟩,⟨Z2986,Z7221,Z2986,Z2986⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4277 u86 86),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1341,(R Z5376 u86 86),Z1341,Z1341⟩,⟨Z2276,Z6432,Z2276,Z2276⟩,⟨(R u127 Z3166 127),(R Z7381 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,(R Z4664 u106 106),Z671,Z671⟩,⟨(R u94 Z1529 94),(R (R Z5583 u48 48) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2524 49),Z6904,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z7677,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4942 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1893,(R (R Z5764 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2767,Z7036,Z2767,Z2767⟩,⟨Z3594,Z7845,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5136,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2130 u106 106),Z6120,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R (R Z7252 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1390,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1390,Z1390⟩,⟨Z2328,Z6476,Z2328,Z2328⟩,⟨(R u94 Z3212 94),(R (R Z7447 u34 34) u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4718 u48 48) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6927,Z2541,Z2541⟩,⟨Z3397,(R (R Z7744 u34 34) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u20 Z922 20),(R Z4967 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1922,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1922,Z1922⟩,⟨Z2800,(R (R Z7097 u34 34) u98 98),Z2800,Z2800⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5000 u76 76),Z1023,Z1023⟩,⟨(R Z1974 u104 104),(R (R Z5833 u48 48) u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,(R Z7152 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z282,(R Z4024 u106 106),Z282,Z282⟩,⟨Z1292,Z5190,Z1292,Z1292⟩,⟨Z2212,(R Z6208 u104 104),Z2212,Z2212⟩,⟨Z3093,(R Z7287 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z525 15),Z4530,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u20 Z1411 20),Z5479,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2365,(R (R Z6567 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u63 Z3244 63),Z7576,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4869 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5710 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6981,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R (R Z7764 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1095,Z1095⟩,⟨(R Z2025 u104 104),(R (R Z5859 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),Z7190,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1322,(R Z5354 u86 86),Z1322,Z1322⟩,⟨Z2241,(R (R Z6312 u34 34) u98 98),Z2241,Z2241⟩,⟨Z3124,(R Z7340 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4620,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1478 94),(R (R Z5547 u48 48) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2401,(R Z6678 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R (R Z7649 u34 34) u98 98) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,(R Z4910 u76 76),Z758,Z758⟩,⟨Z1815,Z5740,Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R Z7018 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,(R Z7822 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3829,(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1168,(R Z5077 u86 86),Z1168,Z1168⟩,⟨Z2053,Z6036,Z2053,Z2053⟩,⟨Z2995,Z7229,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4288 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R Z5380 u86 86),Z1369,Z1369⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6454 u34 34) u98 98),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3188,(R Z7392 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z693,Z4676,Z693,Z693⟩,⟨(R u94 Z1536 94),(R Z5601 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2528 113),(R Z6910 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7681,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4946 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1899,Z1899⟩,⟨Z2774,Z7041,Z2774,Z2774⟩,⟨Z3615,(R Z7852 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,Z5149,Z1259,Z1259⟩,⟨Z2135,Z6140,Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R (R Z7256 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R Z4454 u48 48) u112 112),Z472,Z472⟩,⟨Z1395,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1395,Z1395⟩,⟨Z2338,(R (R Z6535 u34 34) u98 98),Z2338,Z2338⟩,⟨(R u94 Z3216 94),(R Z7458 u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z713 94),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5649 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6936 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R (R Z7748 u34 34) u98 98) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z960,(R Z4971 u76 76),Z960,Z960⟩,⟨Z1927,(R (R Z5803 u48 48) u112 112),Z1927,Z1927⟩,⟨(R Z2804 u86 86),Z7110,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z4980 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1938,(R (R Z5812 u48 48) u112 112),Z1938,Z1938⟩,⟨(R u63 Z2826 63),(R Z7115 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1273,(R (R Z5161 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2143,Z6163,Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R Z7273 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z491,Z4484,Z491,Z491⟩,⟨Z1400,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1400,Z1400⟩,⟨Z2343,(R (R Z6547 u34 34) u98 98),Z2343,Z2343⟩,⟨(R u94 Z3221 94),(R Z7472 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z719,(R (R Z4792 u86 86) u106 106),Z719,Z719⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5659 u48 48) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2576 113),Z6959,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3451,(R (R (R Z7753 u34 34) u98 98) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R Z5010 u76 76),Z1063,Z1063⟩,⟨Z1981,(R Z5840 u106 106),Z1981,Z1981⟩,⟨(R u88 Z2889 88),(R Z7164 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4068 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1303,(R Z5329 u86 86),Z1303,Z1303⟩,⟨Z2219,(R Z6222 u116 116),Z2219,Z2219⟩,⟨Z3107,Z7295,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z556 79),Z4550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1424,Z5506,Z1424,Z1424⟩,⟨(R Z2370 u48 48),Z6608,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3251 127),(R Z7614 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4879 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,Z5720,Z1788,Z1788⟩,⟨Z2664,(R (R Z6996 u34 34) u98 98),Z2664,Z2664⟩,⟨Z3524,(R Z7781 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3794,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1150 u24 24),(R (R Z5040 u76 76) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2033,(R (R Z5870 u48 48) u112 112),Z2033,Z2033⟩,⟨Z2961,Z7197,Z2961,Z2961⟩⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,⟨(R u94 Z1327 94),(R (R Z5366 u86 86) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2251,Z6336,Z2251,Z2251⟩,⟨(R u127 Z3152 127),(R (R Z7358 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4636 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1483 94),Z5561,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6884,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7662,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4919 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1826,(R (R Z5749 u48 48) u112 112),Z1826,Z1826⟩,⟨(R u113 Z2739 113),(R Z7028 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7828 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R u88 Z1217 88),Z5091,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2104,(R Z6075 u104 104),Z2104,Z2104⟩,⟨Z3009,(R Z7235 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4356 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z5385 u86 86),Z1377,Z1377⟩,⟨Z2303,Z6462,Z2303,Z2303⟩,⟨(R Z3200 u30 30),Z7425,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z702,Z4692,Z702,Z702⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5608,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2533 113),Z6916,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,(R (R Z7736 u34 34) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z889,(R (R Z4951 u76 76) u86 86),Z889,Z889⟩,⟨Z1907,(R (R Z5783 u48 48) u112 112),Z1907,Z1907⟩,⟨Z2781,Z7051,Z2781,Z2781⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1958,(R Z5817 u106 106),Z1958,Z1958⟩,⟨(R u127 Z2841 127),(R (R (R Z7130 u34 34) u98 98) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1283,Z5169,Z1283,Z1283⟩,⟨Z2152,Z6186,Z2152,Z2152⟩,⟨Z3068,(R Z7277 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4500 u48 48) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5439 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2348,(R (R Z6555 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z7481,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4822 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2596 49),(R (R Z6972 u34 34) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R (R Z7757 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2001,(R (R (R Z5847 u48 48) u106 106) u112 112),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z7176,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4078 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1315 94),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2229,(R (R Z6254 u34 34) u98 98),Z2229,Z2229⟩,⟨Z3116,(R Z7304 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z587 u4 4),Z4604,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1443 u76 76),(R (R Z5517 u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2394,(R Z6632 u104 104),Z2394,Z2394⟩,⟨(R u127 Z3255 127),Z7626,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4894 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z5727,Z1799,Z1799⟩,⟨Z2668,(R (R Z7000 u34 34) u98 98),Z2668,Z2668⟩,⟨Z3534,(R (R Z7800 u104 104) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z5049 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2040,Z5903,Z2040,Z2040⟩,⟨Z2978,Z7215,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4174 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1333 94),(R Z5371 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2258,(R (R Z6412 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u127 Z3163 127),Z7375,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4656 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R (R Z5577 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6896,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4939 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨Z2750,Z7032,Z2750,Z2750⟩,⟨Z3589,Z7835,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3858,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5108 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2121,Z6104,Z2121,Z2121⟩,⟨(R Z3015 u106 106),(R (R Z7249 u34 34) u98 98),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4406 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R (R Z5390 u86 86) u106 106),Z1387,Z1387⟩,⟨Z2321,(R Z6468 u104 104),Z2321,Z2321⟩,⟨Z3208,Z7432,Z3208,Z3208⟩⟩,⟨⟨Z706,(R (R Z4710 u48 48) u112 112),Z706,Z706⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5623,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2537 113),Z6923,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R Z7740 u34 34) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z914 u84 84),(R Z4963 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1918,Z5791,Z1918,Z1918⟩,⟨Z2791,Z7070,Z2791,Z2791⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R Z4995 u76 76) u106 106),(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5826,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z2850 127),(R (R (R Z7134 u34 34) u98 98) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z272,Z3885,Z272,Z272⟩,⟨Z1288,(R (R Z5187 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2203,(R (R Z6196 u34 34) u98 98),Z2203,Z2203⟩,⟨Z3086,(R Z7284 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z512,Z4522,Z512,Z512⟩,⟨(R u20 Z1408 20),(R (R Z5460 u48 48) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2356,(R (R (R Z6560 u34 34) u98 98) u116 116),Z2356,Z2356⟩,⟨(R u63 Z3237 63),(R Z7571 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4845 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5703 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6977,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R Z7761 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,(R (R (R Z5025 u48 48) u76 76) u112 112),Z1082,Z1082⟩,⟨Z2019,(R (R Z5853 u48 48) u112 112),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z7184,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4098 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1319 94),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2237,Z6292,Z2237,Z2237⟩,⟨(R Z3121 u116 116),(R Z7336 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z591 u4 4),Z4611,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1468 u30 30),(R (R Z5538 u48 48) u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2398 u112 112),Z6655,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3259 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4905 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R Z5735 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R Z7009 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z7810,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u88 Z1162 88),(R Z5054 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2049,Z5922,Z2049,Z2049⟩,⟨Z2989,Z7222,Z2989,Z2989⟩⟩,⟨⟨(R u88 Z393 88),(R Z4278 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,(R Z5377 u86 86),Z1343,Z1343⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6444,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3175,Z7388,Z3175,Z3175⟩⟩,⟨⟨Z676,(R Z4668 u106 106),Z676,Z676⟩,⟨(R u94 Z1530 94),(R (R Z5594 u48 48) u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),Z6905,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7678,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4943 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,Z5765,Z1894,Z1894⟩,⟨Z2768,Z7037,Z2768,Z2768⟩,⟨Z3595,(R Z7846 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5139,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z6123,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z7253 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4442 u106 106),Z459,Z459⟩,⟨Z1392,(R (R Z5400 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2329,(R Z6482 u116 116),Z2329,Z2329⟩,⟨(R u94 Z3213 94),(R (R Z7448 u34 34) u98 98),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z710,(R (R Z4720 u48 48) u112 112),Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5639 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6928,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R (R (R Z7745 u34 34) u98 98) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u20 Z924 20),(R Z4968 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1923,(R Z5799 u106 106),Z1923,Z1923⟩,⟨(R Z2801 u86 86),(R Z7100 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5002 u76 76),Z1025,Z1025⟩,⟨(R Z1975 u98 98),(R (R Z5834 u48 48) u112 112),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2871,(R Z7154 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z288,(R (R Z4034 u48 48) u112 112),Z288,Z288⟩,⟨Z1296,Z5192,Z1296,Z1296⟩,⟨Z2214,Z6212,Z2214,Z2214⟩,⟨Z3094,Z7289,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),Z4534,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1412 20),(R (R Z5484 u48 48) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2366,(R (R Z6568 u34 34) u98 98),Z2366,Z2366⟩,⟨(R u63 Z3247 63),(R (R (R Z7590 u34 34) u98 98) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4872 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5713 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7765 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5033 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2027 u104 104),(R (R Z5863 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1323,(R (R Z5356 u86 86) u106 106),Z1323,Z1323⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z7341,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4624 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1479 94),(R Z5552 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6688,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R (R Z7650 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z759 15),(R Z4911 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R (R Z5743 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R (R Z7019 u104 104) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,(R Z7823 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3830,(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1171,(R Z5078 u86 86),Z1171,Z1171⟩,⟨(R Z2054 u48 48),Z6054,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2998,Z7230,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z5381 u86 86),Z1370,Z1370⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6455 u34 34) u98 98),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3189,(R Z7395 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4678 u48 48) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1538 94),(R (R Z5604 u48 48) u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2529 113),Z6911,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7682 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4947 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,(R Z5773 u106 106),Z1900,Z1900⟩,⟨Z2776,(R (R Z7043 u34 34) u98 98),Z2776,Z2776⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R (R Z5153 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2137,(R Z6144 u104 104),Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R Z7262 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z474,(R (R Z4456 u48 48) u112 112),Z474,Z474⟩,⟨(R u20 Z1396 20),(R Z5405 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2339,(R (R Z6536 u34 34) u98 98),Z2339,Z2339⟩,⟨Z3217,Z7459,Z3217,Z3217⟩⟩,⟨⟨(R u94 Z714 94),Z4757,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5650,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6937,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R (R (R Z7749 u34 34) u98 98) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z961,(R (R (R Z4975 u48 48) u76 76) u112 112),Z961,Z961⟩,⟨Z1928,Z5804,Z1928,Z1928⟩,⟨(R Z2805 u86 86),(R Z7111 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R Z4981 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1939,(R (R Z5813 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u127 Z2834 127),Z7116,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1274,Z5162,Z1274,Z1274⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z7274 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,(R Z4488 u106 106),Z502,Z502⟩,⟨Z1401,(R Z5415 u86 86),Z1401,Z1401⟩,⟨Z2344,(R (R Z6548 u34 34) u98 98),Z2344,Z2344⟩,⟨(R u94 Z3222 94),Z7474,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1629 u30 30),(R (R Z5676 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6961 u34 34) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3452,(R (R Z7754 u34 34) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R Z5011 u76 76),Z1064,Z1064⟩,⟨Z1983,(R Z5841 u106 106),Z1983,Z1983⟩,⟨(R u88 Z2900 88),Z7165,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4070 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1304,(R Z5330 u86 86),Z1304,Z1304⟩,⟨Z2223,Z6232,Z2223,Z2223⟩,⟨Z3109,(R (R Z7297 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4574 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,Z5510,Z1427,Z1427⟩,⟨Z2382,Z6611,Z2382,Z2382⟩,⟨(R u127 Z3252 127),(R Z7617 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R (R Z5721 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u20 Z2665 20),(R (R Z6997 u34 34) u98 98),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3527,Z7786,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3797,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u24 24),(R (R Z5041 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2034,(R (R Z5871 u48 48) u112 112),Z2034,Z2034⟩,⟨Z2965,Z7198,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨Z1329,(R Z5367 u86 86),Z1329,Z1329⟩,⟨Z2252,Z6344,Z2252,Z2252⟩,⟨(R u127 Z3153 127),(R (R (R Z7359 u34 34) u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4637,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5562 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6886,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7664 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4920 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1835,(R Z5754 u106 106),Z1835,Z1835⟩,⟨(R u113 Z2743 113),Z7029,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3577,(R Z7829 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1218 88),(R (R Z5098 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,(R Z6076 u104 104),Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z7236,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1381,Z1381⟩,⟨Z2304,Z6464,Z2304,Z2304⟩,⟨(R Z3201 u30 30),(R Z7427 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4694 u48 48) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5613 u48 48) u112 112),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2534 113),Z6917,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R (R Z7737 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4952 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1911,(R (R Z5784 u48 48) u112 112),Z1911,Z1911⟩,⟨Z2782,(R (R Z7058 u34 34) u98 98),Z2782,Z2782⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z979 20),(R Z4988 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1959,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1959,Z1959⟩,⟨(R u127 Z2846 127),(R (R Z7131 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨Z1285,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1285,Z1285⟩,⟨Z2155,Z6188,Z2155,Z2155⟩,⟨Z3071,Z7278,Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4506,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),Z5443,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2353,(R (R Z6556 u34 34) u98 98),Z2353,Z2353⟩,⟨(R u63 Z3233 63),(R Z7486 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4831 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5694 u48 48) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2597 49),Z6973,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7758 u34 34) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),(R Z5019 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2003,(R (R (R Z5848 u48 48) u106 106) u112 112),Z2003,Z2003⟩,⟨(R u49 Z2921 49),(R (R Z7178 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4080 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1316,(R Z5341 u86 86),Z1316,Z1316⟩,⟨Z2230,(R (R Z6255 u34 34) u98 98),Z2230,Z2230⟩,⟨(R Z3118 u116 116),Z7305,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z588,(R (R Z4606 u48 48) u112 112),Z588,Z588⟩,⟨(R (R Z1445 u76 76) u84 84),Z5518,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6640 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4898 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,(R (R Z5728 u48 48) u112 112),Z1800,Z1800⟩,⟨Z2700,Z7004,Z2700,Z2700⟩,⟨Z3536,(R Z7801 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2042,Z5907,Z2042,Z2042⟩,⟨Z2981,(R (R Z7217 u34 34) u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z4176 u48 48) u112 112),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1334,(R Z5373 u86 86),Z1334,Z1334⟩,⟨Z2262,Z6420,Z2262,Z2262⟩,⟨(R u127 Z3164 127),(R Z7378 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5581 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6899,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7671 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4940 u76 76) u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1873,Z5760,Z1873,Z1873⟩,⟨Z2753,(R Z7034 u116 116),Z2753,Z2753⟩,⟨Z3591,(R Z7843 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5111 u48 48) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,Z6108,Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R (R (R Z7250 u34 34) u98 98) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4408 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1388,Z1388⟩,⟨Z2326,Z6472,Z2326,Z2326⟩,⟨(R u94 Z3210 94),Z7433,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4712 u48 48) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5628 u48 48) u112 112),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2538 113),Z6924,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,(R (R (R Z7741 u34 34) u98 98) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R Z915 u86 86),(R Z4964 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1919,(R (R Z5792 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2793,Z7080,Z2793,Z2793⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5828 u48 48) u112 112),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7135 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z273,Z3886,Z273,Z273⟩,⟨Z1290,(R (R Z5188 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2209,Z6204,Z2209,Z2209⟩,⟨Z3087,Z7285,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),(R Z4526 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1409 20),Z5464,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2357,(R (R Z6563 u34 34) u98 98),Z2357,Z2357⟩,⟨(R u63 Z3239 63),Z7573,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4855 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5704 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6979 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z7762 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1083,(R Z5026 u76 76),Z1083,Z1083⟩,⟨Z2022,(R (R Z5857 u48 48) u112 112),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z7186,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1320 94),(R Z5349 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2238,Z6304,Z2238,Z2238⟩,⟨(R Z3122 u116 116),Z7338,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z618,Z4612,Z618,Z618⟩,⟨(R Z1470 u30 30),Z5539,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2399 u106 106),Z6668,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7647 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4907 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,(R Z5736 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2707 49),Z7011,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R Z7815 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3826,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u88 Z1165 88),(R Z5056 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2051 u48 48),Z5939,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2990,Z7225,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4279 u86 86),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1356,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1356,Z1356⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6448,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3177,(R Z7389 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z682,(R Z4672 u106 106),Z682,Z682⟩,⟨(R u94 Z1532 94),Z5598,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2526 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u112 112),(R Z7679 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4944 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R Z5768 u106 106),Z1896,Z1896⟩,⟨Z2769,Z7038,Z2769,Z2769⟩,⟨Z3613,Z7848,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5144 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z2133 u106 106),(R (R Z6131 u34 34) u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z7254 u34 34) u98 98) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z463,(R Z4444 u106 106),Z463,Z463⟩,⟨Z1393,(R (R Z5401 u86 86) u106 106),Z1393,Z1393⟩,⟨Z2330,(R Z6483 u116 116),Z2330,Z2330⟩,⟨Z3214,(R (R (R Z7450 u34 34) u98 98) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u94 Z711 94),Z4732,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5643 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6929 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7746 u34 34) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z925 20),(R Z4969 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1924,(R Z5800 u106 106),Z1924,Z1924⟩,⟨(R Z2802 u86 86),Z7102,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z5003 u76 76),Z1027,Z1027⟩,⟨(R (R Z1976 u98 98) u104 104),Z5835,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2876,(R (R Z7155 u104 104) u116 116),Z2876,Z2876⟩⟩,⟨⟨Z291,(R (R Z4036 u48 48) u112 112),Z291,Z291⟩,⟨Z1297,(R Z5316 u86 86),Z1297,Z1297⟩,⟨Z2215,Z6214,Z2215,Z2215⟩,⟨Z3096,(R Z7290 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4538 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1413,Z1413⟩,⟨Z2367,Z6583,Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R (R Z7591 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4873,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z5715,Z1770,Z1770⟩,⟨(R Z2645 u116 116),(R (R Z6993 u34 34) u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3496,(R (R (R Z7766 u34 34) u98 98) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5034 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2028 u104 104),(R (R Z5864 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z7193,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4114 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1324,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1324,Z1324⟩,⟨Z2245,Z6320,Z2245,Z2245⟩,⟨(R u63 Z3128 63),(R (R (R Z7355 u34 34) u98 98) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4626,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1480 94),(R (R Z5555 u48 48) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6695,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7651 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4912 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,Z5744,Z1818,Z1818⟩,⟨(R u113 Z2732 113),(R Z7020 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R (R Z7824 u104 104) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z3831,(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1174,(R Z5079 u86 86),Z1174,Z1174⟩,⟨(R Z2055 u48 48),(R (R Z6063 u34 34) u98 98),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3002,(R Z7231 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5382 u86 86),Z1371,Z1371⟩,⟨Z2295,(R (R Z6456 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3194,(R (R Z7413 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4680 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1539 94),Z5605,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2530 113),Z6912,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7684,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,(R (R Z5775 u48 48) u112 112),Z1901,Z1901⟩,⟨Z2777,(R Z7046 u104 104),Z2777,Z2777⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,Z5154,Z1262,Z1262⟩,⟨Z2139,Z6151,Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z7263,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z475,Z4462,Z475,Z475⟩,⟨Z1397,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1397,Z1397⟩,⟨Z2340,(R (R Z6539 u34 34) u98 98),Z2340,Z2340⟩,⟨(R u94 Z3218 94),Z7466,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z715,(R Z4761 u106 106),Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5652,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6939 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,(R (R (R Z7750 u34 34) u98 98) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z962,(R Z4976 u76 76),Z962,Z962⟩,⟨Z1932,Z5805,Z1932,Z1932⟩,⟨Z2806,Z7112,Z2806,Z2806⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z4982 u76 76),Z969,Z969⟩,⟨Z1940,Z5814,Z1940,Z1940⟩,⟨(R u127 Z2837 127),(R (R Z7128 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1277,Z5163,Z1277,Z1277⟩,⟨Z2148,Z6168,Z2148,Z2148⟩,⟨(R u127 Z3062 127),(R (R Z7275 u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4496,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1402 20),(R Z5416 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2345,(R (R Z6551 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u94 Z3223 94),Z7479,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4797 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5678,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,Z6966,Z2594,Z2594⟩,⟨Z3454,(R (R Z7755 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,(R Z5012 u76 76),Z1065,Z1065⟩,⟨Z1984,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1984,Z1984⟩,⟨(R (R Z2906 u104 104) u116 116),Z7166,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4072 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1308,(R Z5331 u86 86),Z1308,Z1308⟩,⟨Z2224,Z6236,Z2224,Z2224⟩,⟨Z3110,Z7298,Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4576 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1433,Z5511,Z1433,Z1433⟩,⟨Z2383,Z6624,Z2383,Z2383⟩,⟨(R u127 Z3253 127),(R Z7624 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4888 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,Z5722,Z1797,Z1797⟩,⟨(R u20 Z2666 20),(R (R (R Z6998 u34 34) u98 98) u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3528,(R Z7798 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u24 24),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2036,Z5872,Z2036,Z2036⟩,⟨Z2968,(R Z7199 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4164 u106 106),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u94 Z1331 94),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2256,Z6404,Z2256,Z2256⟩,⟨(R u127 Z3154 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4648,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6889,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z7665,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4937 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u68 Z1853 68),(R (R Z5757 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2744 113),Z7030,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R (R Z7830 u104 104) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1228 88),Z5100,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,Z6080,Z2108,Z2108⟩,⟨Z3013,Z7237,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),(R Z4396 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z5387 u86 86),Z1382,Z1382⟩,⟨Z2318,(R Z6466 u104 104),Z2318,Z2318⟩,⟨(R Z3202 u30 30),Z7429,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z704,(R (R Z4696 u48 48) u112 112),Z704,Z704⟩,⟨(R u94 Z1549 94),(R (R Z5621 u48 48) u112 112),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2535 113),Z6920,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,(R (R (R Z7738 u34 34) u98 98) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4954 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1912,(R (R Z5785 u48 48) u112 112),Z1912,Z1912⟩,⟨Z2787,(R Z7061 u104 104),Z2787,Z2787⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z985 20),(R Z4989 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1960,(R Z5821 u106 106),Z1960,Z1960⟩,⟨(R u127 Z2847 127),(R (R Z7132 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨Z1286,(R (R Z5179 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2189,(R (R Z6194 u34 34) u98 98),Z2189,Z2189⟩,⟨Z3080,Z7281,Z3080,Z3080⟩⟩,⟨⟨(R Z510 u106 106),Z4512,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨Z2354,(R (R (R Z6558 u34 34) u98 98) u116 116),Z2354,Z2354⟩,⟨(R u63 Z3234 63),Z7488,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4834 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5698 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6974,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R Z7759 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R (R Z5022 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R Z7181 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4088 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1317,(R Z5343 u86 86),Z1317,Z1317⟩,⟨Z2235,(R (R Z6256 u34 34) u98 98),Z2235,Z2235⟩,⟨(R Z3119 u116 116),(R (R Z7333 u34 34) u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4608 u48 48) u112 112),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5519,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6643 u104 104) u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4899 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5733 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R Z7006 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,(R Z7802 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2043,(R (R Z5914 u34 34) u98 98),Z2043,Z2043⟩,⟨Z2984,(R Z7220 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u68 Z390 68),Z4188,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1338,(R (R Z5375 u86 86) u106 106),Z1338,Z1338⟩,⟨(R Z2263 u48 48),Z6431,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3165 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R (R (R Z4660 u48 48) u106 106) u112 112),Z669,Z669⟩,⟨(R u94 Z1527 94),(R (R Z5582 u48 48) u112 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2519 49),Z6901,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3295 127),(R Z7672 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4941 u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R Z5761 u106 106),Z1892,Z1892⟩,⟨Z2762,(R Z7035 u116 116),Z2762,Z2762⟩,⟨Z3593,Z7844,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5116,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2125,Z6112,Z2125,Z2125⟩,⟨(R Z3017 u106 106),(R (R Z7251 u34 34) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4420,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R (R Z5397 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2327,Z6474,Z2327,Z2327⟩,⟨Z3211,(R (R (R Z7446 u34 34) u98 98) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z708,(R (R Z4716 u48 48) u112 112),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6925 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z7743 u34 34) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z917,(R Z4966 u76 76),Z917,Z917⟩,⟨Z1920,(R Z5796 u106 106),Z1920,Z1920⟩,⟨Z2796,Z7095,Z2796,Z2796⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R Z4999 u76 76),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5832 u48 48) u112 112),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2855,(R (R Z7136 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z277,(R (R Z3959 u48 48) u112 112),Z277,Z277⟩,⟨Z1291,(R (R Z5189 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2210,(R Z6207 u104 104),Z2210,Z2210⟩,⟨Z3091,Z7286,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),(R Z4528 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,(R (R Z5477 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2358,(R (R Z6564 u34 34) u98 98),Z2358,Z2358⟩,⟨(R u63 Z3242 63),(R Z7575 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4864 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6980,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R (R (R Z7763 u34 34) u98 98) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,(R Z5027 u76 76),Z1086,Z1086⟩,⟨(R Z2024 u104 104),(R (R Z5858 u48 48) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z7189,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4102 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1321 94),(R Z5350 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2240,(R (R Z6311 u34 34) u98 98),Z2240,Z2240⟩,⟨(R Z3123 u116 116),Z7339,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4616,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1471 u30 30),Z5540,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6672,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4909 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R (R Z5739 u48 48) u112 112),Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z7017 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7819 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z3827,(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨Z1167,(R Z5074 u86 86),Z1167,Z1167⟩,⟨(R Z2052 u48 48),Z6032,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2992,(R (R Z7228 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4280 u86 86),Z406,Z406⟩,⟨Z1366,(R Z5379 u86 86),Z1366,Z1366⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6453 u34 34) u98 98),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3183,Z7390,Z3183,Z3183⟩⟩,⟨⟨Z689,Z4674,Z689,Z689⟩,⟨(R u94 Z1533 94),Z5599,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2527 113),Z6908,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7680,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,(R Z5769 u106 106),Z1897,Z1897⟩,⟨Z2773,Z7040,Z2773,Z2773⟩,⟨Z3614,(R Z7850 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3864,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z5148,Z1236,Z1236⟩,⟨(R Z2134 u106 106),(R (R Z6132 u34 34) u98 98),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z7255 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4446,Z471,Z471⟩,⟨Z1394,(R (R Z5402 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2331,Z6492,Z2331,Z2331⟩,⟨Z3215,(R (R Z7451 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨Z712,(R Z4733 u76 76),Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5647 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6930,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7747 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z926 20),(R Z4970 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1926,Z5802,Z1926,Z1926⟩,⟨(R Z2803 u86 86),(R (R Z7108 u34 34) u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1046,Z1046⟩,⟨Z1978,(R Z5838 u106 106),Z1978,Z1978⟩,⟨(R Z2881 u24 24),(R Z7157 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4050 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1298,(R Z5318 u86 86),Z1298,Z1298⟩,⟨Z2217,Z6216,Z2217,Z2217⟩,⟨Z3100,(R Z7291 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4540 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u20 Z1414 20),(R Z5492 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2368,Z6596,Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R (R Z7595 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4874,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,(R Z5718 u106 106),Z1786,Z1786⟩,⟨(R u20 Z2654 20),(R (R (R Z6994 u34 34) u98 98) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3510,(R (R (R Z7767 u34 34) u98 98) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1129,Z1129⟩,⟨Z2029,(R (R Z5865 u48 48) u112 112),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7195 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4116 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1325 94),(R Z5363 u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2246,(R Z6324 u104 104),Z2246,Z2246⟩,⟨(R u63 Z3140 63),(R (R Z7356 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4632,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1481 94),(R Z5559 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6703 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7655,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1823,(R (R Z5747 u48 48) u112 112),Z1823,Z1823⟩,⟨(R u113 Z2733 113),Z7022,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3564,(R Z7825 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z3832,(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1181,(R (R Z5081 u86 86) u106 106),Z1181,Z1181⟩,⟨(R Z2056 u48 48),(R (R Z6064 u34 34) u98 98),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3004,Z7233,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z434 65),(R Z4344 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5383 u86 86) u106 106),Z1375,Z1375⟩,⟨Z2300,Z6458,Z2300,Z2300⟩,⟨Z3198,Z7421,Z3198,Z3198⟩⟩,⟨⟨(R Z696 u30 30),Z4686,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1542 94),Z5606,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2531 113),(R Z6914 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7685 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z864,(R (R Z4949 u76 76) u86 86),Z864,Z864⟩,⟨Z1905,(R (R Z5779 u48 48) u112 112),Z1905,Z1905⟩,⟨Z2778,Z7048,Z2778,Z2778⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,Z5157,Z1264,Z1264⟩,⟨Z2140,Z6152,Z2140,Z2140⟩,⟨(R u127 Z3051 127),(R Z7269 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z478,Z4470,Z478,Z478⟩,⟨Z1398,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1398,Z1398⟩,⟨Z2341,(R (R Z6540 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u94 Z3219 94),(R Z7470 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4764 u48 48) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z6941,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R (R (R (R Z7751 u34 34) u98 98) u104 104) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z964 u84 84),(R Z4977 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1933,(R (R Z5807 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z7113,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34866 ok34866)
