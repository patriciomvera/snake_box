import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s35600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 8117450179329202356244) (lf 57349)) (node (lf 1564833) (lf 7084333429808762830864) (lf 8707854102468317904964) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 837765192095268910) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 108864469893190) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740061028098951421958) (lf 3309929) (lf 990895278289027108) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 116553870114840) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254456089526284) (lf 8855446078252865290324) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7986913395) (lf 1062924286098178056) (lf 7986913395) (lf 7986913395))) (node (node (lf 26940249612297) (lf 878301993364799516) (lf 846774590507466800) (lf 26940249612297)) (node (lf 1466419) (lf 7822239228152575868956) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 860278798225293332) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754267504860) (lf 828739301008506892) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1677893641) (lf 1116999922857476160) (lf 882803390479368242) (lf 1677893641)) (node (lf 66524279136297) (lf 8855401018067335692328) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 105015306240048) (lf 15101305051) (lf 15101305051)) (node (lf 3408145) (lf 747678904554389524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3244363) (lf 1062930883168501780) (lf 1597575)) (node (lf 4362346521) (lf 8855391997673941401616) (lf 111058459885642) (lf 4362346521)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 120959097700444) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9597722763) (lf 3252619) (lf 115455700910116) (lf 9597722763)) (node (lf 57728185999369) (lf 1116998268757737496) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974479) (lf 860285394489851912) (lf 1974479) (lf 1974479)) (node (lf 112434528969722038816768052) (lf 909801896485978120) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 1062950674377408560) (lf 5570453523)) (node (lf 31339638579221) (lf 9150593952646429409308) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 945837291984273428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105583) (lf 8707628891700623392780) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 97864320352306) (lf 14698111123)) (node (lf 105565532897448) (lf 12482723892) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827031) (lf 882803388063408178) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 6936723450620822208532) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 93466273333284) (lf 4630683653)) (node (lf 417827) (lf 11274616856) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 1008923970718318644) (lf 13893165191) (lf 13893165191)) (node (lf 7584194667) (lf 630578717843881992) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 6936777503711955402790) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 1117024657037197336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 1062924286098661384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 846751503716155400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 14631329882) (lf 945864778902454320) (lf 46731190542357)) (node (lf 64325524299797) (lf 8264925063722461151272) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549291054145634328) (lf 107758515421220) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8657969249) (lf 801717707270930444) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 1008885487810838544) (lf 8707854095871248138296) (lf 85837127663780156267462668)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 101162855161912) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 909808493555744788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 909824986230177828) (lf 11208302727)) (node (lf 100617059377319) (lf 14227767320) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 8265105220901695832128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 7453151213295266594824) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 113262784528408) (lf 1062940778773151782) (lf 9731956871)) (node (lf 1071961176664260750) (lf 102265050841116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 891789698409218060) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056435) (lf 1062924286635638792) (lf 2056435) (lf 2056435))) (node (node (lf 954848892909928580) (lf 927841589735833654) (lf 120954064437296) (lf 954848892909928580)) (node (lf 100617327796375) (lf 7822284270745919422504) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 8264898028930557345808) (lf 1062952873401057340) (lf 121508719730837)) (node (lf 106115557187741) (lf 136353267253326) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 107764958167108) (lf 7315726437) (lf 7315726437)) (node (lf 3309875) (lf 6936804515414115024916) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 7748524305053594992660) (lf 90119)) (node (lf 1564827) (lf 9150368766067990708240) (lf 1062957271984472132) (lf 1564827)) (node (lf 141300197728441) (lf 1080959575597154350) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 111063493050442) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520455) (lf 3342701) (lf 909834881834975268) (lf 11342520455)) (node (lf 31338833174537) (lf 136347495333912) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339946054) (lf 9150593984532266614870) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 6936723444023752441864) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035244966473436872712) (lf 963859940924637212) (lf 945853783786012720) (lf 10035244966473436872712)) (node (lf 63225878470707) (lf 8265006121918684200988) (lf 63225878470707) (lf 63225878470707)) (node (lf 990909030104334484) (lf 81370236190740) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 137454792966332) (lf 909804095509135372) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 84626873552489231146975240) (lf 1008919579315667022) (lf 7748524321546269409330) (lf 84626873552489231146975240)) (node (lf 66524816023605) (lf 9150593959243499175976) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 107758515421232) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 828743699055018004) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3457357) (lf 801731996492808228) (lf 1335443)) (node (lf 6510092321) (lf 9150548910053085855760) (lf 115456506396754) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 1116992771199516724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 120959097798748) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3219847) (lf 129749620686884) (lf 11476787339)) (node (lf 101166412513416) (lf 1117005965339246616) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174932113) (lf 891817738707189768) (lf 16174932113) (lf 16174932113)) (node (lf 8121147479) (lf 1062924286098276360) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1597492) (lf 909830483788398640) (lf 12013707411)) (node (lf 64325524299827) (lf 102265856147496) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 1062930883168428052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 882782497342357516) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 1117015865977405536) (lf 7305793459875714990136) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 14362001460) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 17248821469) (lf 909832140035276850) (lf 17248821469) (lf 17248821469)) (node (lf 3522845) (lf 747678908983590932) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 107756703318052) (lf 13221568645)) (node (lf 29139809902597) (lf 954855485616750616) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630405) (lf 8265006136212335362102) (lf 1630405) (lf 1630405)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957))) (node (node (lf 85771571798154) (lf 1080953530431176720) (lf 7453331373773036159014) (lf 85771571798154)) (node (lf 26941189349415) (lf 6715371533333206204444) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 105012755988492) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 882780300735184904) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 108859436351536) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 837761893560385576) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978075) (lf 111057050353700) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105585) (lf 828739304229896204) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 7305793462074738245692) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 113262583201856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 945859282216828988) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1062930883168043028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1062947375842476068) (lf 13355901063)) (node (lf 127005875314855) (lf 16107044888) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241738821) (lf 9150666030031676768320) (lf 6241738821) (lf 6241738821)) (node (lf 62129856946225) (lf 666607519426314248) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892706443) (lf 119859854393368) (lf 93466273382442) (lf 13892706443)) (node (lf 26941189333009) (lf 117658213859356) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158293) (lf 945860934504169484) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 1080963977066709046) (lf 6936804531906789441586) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 105014501474342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 7748542315054057996300) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 9664102416) (lf 891820485338775620) (lf 8117414157133615939732)) (node (lf 105565801365660) (lf 131955623329876) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852630117) (lf 107764958265412) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 828743702276407316) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 909808495569223700) (lf 1106053)) (node (lf 1826959) (lf 1080943082922737680) (lf 945864781184254022) (lf 1826959)) (node (lf 1153027620231151776) (lf 8265069182209072152622) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1108016365720617126) (lf 111063493148746) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11342585993) (lf 3482023) (lf 107759924707364) (lf 11342585993)) (node (lf 26940786647049) (lf 1116992771199516696) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 860264503768612872) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 7305676339897124077576) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 97864319909936) (lf 9731940489)) (node (lf 133603213598867) (lf 7896161312436369653788) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960574849172) (lf 860288693830090772) (lf 120960574849172) (lf 120960574849172)) (node (lf 1056879) (lf 1062926485121433612) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 1008922877850550356) (lf 909824988243640370) (lf 6107144219)) (node (lf 35737953443865) (lf 102266258800686) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832803997) (lf 120959097602096) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 909808493555646484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3440975) (lf 909818389160312868) (lf 872488965)) (node (lf 12953329809) (lf 756690501989793816) (lf 129750157590632) (lf 12953329809)) (node (lf 1026937276495052932) (lf 1008911876090232884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 12818743400) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3408255) (lf 801731996492890150) (lf 13624500363)) (node (lf 10994520702000933650442) (lf 1117009263874179096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16175079569) (lf 945830694914506760) (lf 16175079569) (lf 16175079569)) (node (lf 16712130791) (lf 7453286321284087955464) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 13087801408) (lf 103361878130736) (lf 12013756563)) (node (lf 33538930286629) (lf 117659019165736) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967255) (lf 105014769303588) (lf 8120967255) (lf 8120967255)) (node (lf 2023615) (lf 990868890009862156) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 756683904919994384) (lf 882806689014251576) (lf 33537050976269)) (node (lf 32439015923739) (lf 16643981364) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 105015306780722) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 6936741465019331723284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 120952453464100) (lf 882786900221427845)) (node (lf 88255274414891845003001860) (lf 1080956277062172696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13289160840) (lf 8855301948771138011194) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 8707493781512778776584) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 286744) (lf 882796793409601574) (lf 1140973579)) (node (lf 91277957943850287122169870) (lf 7895963154052764991516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 105012756086796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181909238) (lf 909801898499457032) (lf 17181909238) (lf 17181909238))) (node (node (lf 83418980840616371454885892) (lf 16644595832) (lf 1062960569982206000) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 963862685005807656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 120952655151140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018081) (lf 7748479264659274694668) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 8264843985735028801552) (lf 7453376421863937851452) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 123158187999296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 103361878417468) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 7231925398996240449556) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 891813885987192868) (lf 13745036271623)) (node (lf 8486322024707362447522) (lf 864786790262095896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241738765) (lf 9150539936938691559502) (lf 6241738765) (lf 6241738765)) (node (lf 13577312605488510992432) (lf 828737101985251336) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 131954482479128) (lf 7453331375972059414570) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 136349911810076) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433477) (lf 76972794044428) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 7453151215494289850380) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 927843788759089210) (lf 8117414167024857743410) (lf 14429642899)) (node (lf 1515577) (lf 8265069178910537269288) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 882810541734133802) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 909804098328018956) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 113259361976336) (lf 909834883848290372) (lf 270363)) (node (lf 516143) (lf 136353804124246) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 945864786217418822) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 7453331363877431509012) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 945837292588253204) (lf 1597573)) (node (lf 2214830097) (lf 8855301925681393827856) (lf 945866979402203210) (lf 2214830097)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 1062964973599031378) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033271307) (lf 3195253) (lf 990902974870536228) (lf 5033271307)) (node (lf 57727112224777) (lf 954868679756480536) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714383) (lf 105012487553032) (lf 16040714383) (lf 16040714383)) (node (lf 64329148440629) (lf 828737101985349640) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1204243) (lf 13087604776) (lf 909828284765110320) (lf 1204243)) (node (lf 1089973376418857106) (lf 9150539909450900865052) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038389123694614) (lf 891794096455729172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007711) (lf 747674510937079820) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 945853786067976242) (lf 10537361547)) (node (lf 106115288719529) (lf 123156980039726) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 12818743344) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 1062930883167944724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 801734195516096548) (lf 1409392645)) (node (lf 1335331) (lf 954848888546885656) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 963886874261880884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957195) (lf 107212047581200) (lf 909818389160394790) (lf 1140957195)) (node (lf 102816082649227) (lf 1008926169741606936) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 105012488110088) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 8707664918298619166728) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 14228676692) (lf 107759119401008) (lf 1220629)) (node (lf 64325255864357) (lf 136350717116456) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256153) (lf 105015708942372) (lf 6510256153) (lf 6510256153)) (node (lf 9445859000902036996286) (lf 6936777489418304241676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85835946946058649289785356) (lf 819734300642705424) (lf 8707755016679445807160) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 990896933730746424) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 828743699055116308) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 828760191729549348) (lf 4764803079)) (node (lf 30239724199943) (lf 12214255640) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302214667) (lf 8043735284817523802176) (lf 5302214667) (lf 5302214667)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 13086654488) (lf 8707755006783841157158) (lf 5301723147)) (node (lf 131403384971407) (lf 9150341751067296202780) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820755) (lf 846753702135431180) (lf 6241820755) (lf 6241820755)) (node (lf 140754200477880) (lf 990866691792273416) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85771907383428) (lf 116559171977268) (lf 1062964968028782640) (lf 85771907383428)) (node (lf 135802102669491) (lf 7084369471799921393704) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 129749620613156) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7453367388276404027404) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 7084306408210998558736) (lf 909830486607085628) (lf 121506840682637)) (node (lf 33539064504349) (lf 117661569302606) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 909834883244310596) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 8117369114535909539860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 1062950674377408548) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1080959575597105176) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 8265105231896812109908) (lf 7315431437) (lf 7315431437)) (node (lf 16175194349) (lf 909801896485879816) (lf 16175194349) (lf 16175194349))) (node (node (lf 26939175854089) (lf 878294296783290396) (lf 7748542331546732412970) (lf 26939175854089)) (node (lf 62126769446929) (lf 864776894657495068) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995510293) (lf 105012756643852) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248919773) (lf 666609718449569804) (lf 17248919773) (lf 17248919773))) (node (node (lf 963870385950048390) (lf 963875884313002048) (lf 7305793456577180106802) (lf 963870385950048390)) (node (lf 35737953558569) (lf 8855392010868080934952) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 105014769811498) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 8707854071681992327180) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 123154966773776) (lf 945863680867319876) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 108864469794886) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 8707709960891962720276) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 882786897804951572) (lf 155653)) (node (lf 1826977) (lf 7822203192758487072784) (lf 990899677946413124) (lf 1826977)) (node (lf 96718788228421268288176160) (lf 864786790262145070) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798663) (lf 108859436556358) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740061028098951421956) (lf 3342697) (lf 103361072824356) (lf 9740061028098951421956)) (node (lf 31339370061863) (lf 117653515960344) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495254456089477132) (lf 9150666041026793046100) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8255348851) (lf 74774575611912) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035172900632860393480) (lf 927831143905607708) (lf 882803388063301680) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 8855274910680699322396) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112149942421) (lf 860280997248581652) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754267504828) (lf 846753699786424332) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 3825410069) (lf 954876381639639118) (lf 8707746006181656166450) (lf 3825410069)) (node (lf 66524279136281) (lf 9150548923247225389096) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 105015708942384) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440913) (lf 765693303332306964) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3342667) (lf 81371645935636) (lf 1204363)) (node (lf 6509830169) (lf 9150539902853831098384) (lf 1062960570519355466) (lf 6509830169)) (node (lf 1663171) (lf 864791188308672564) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 120953259155548) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3424633) (lf 115456506216484) (lf 10403029131)) (node (lf 101716168335497) (lf 954876376337989656) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695889) (lf 860288693024784392) (lf 1695889) (lf 1695889)) (node (lf 13724904574675183108148) (lf 945830694041813000) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 82814444134824463330082835) (lf 1116985077504344104) (lf 101162854842416) (lf 82814444134824463330082835)) (node (lf 64325255864371) (lf 95668786282536) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 990873288258060308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105567) (lf 801717702841729036) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 1080987066810892384) (lf 1062947376379822130) (lf 12550627467)) (node (lf 1116998273120780456) (lf 12885426228) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 7231871355800711905300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 97859890708516) (lf 4630814725)) (node (lf 1368227) (lf 92362466721816) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 1080981565829988404) (lf 15503909063) (lf 15503909063)) (node (lf 7584194661) (lf 6567671468958578475016) (lf 7584194661) (lf 7584194661))) (node (node (lf 702640716170477700) (lf 954852740864573456) (lf 7231925408891845099558) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 92369446043676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953392339) (lf 105012488208392) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 15033172003) (lf 990900775847247920) (lf 46732801155093)) (node (lf 64324987297813) (lf 8855220874082240544808) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248285167640) (lf 108864469516324) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8657969217) (lf 7231952416195958210572) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 1080943082922508304) (lf 990893080876646456) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 882810542942093372) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 945837291111579668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 945853783786012708) (lf 11208351879)) (node (lf 96218610196615) (lf 14362001432) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 8855401031261475225664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 7748299118475156291592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 116561319460888) (lf 828755793683021866) (lf 11745239183)) (node (lf 1071961176664227982) (lf 105563585773596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 909804095509356556) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056427) (lf 666609713080860684) (lf 2056427) (lf 2056427))) (node (node (lf 116558702747780) (lf 954863187500105782) (lf 129749620686896) (lf 116558702747780)) (node (lf 135801968418983) (lf 7896071247040891846696) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 860288695038050342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 882782500563746828) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 8855193839290336739344) (lf 103361878491196) (lf 121508719730829)) (node (lf 12953559227) (lf 117661971955796) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 107759119622212) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 7231952420594004721684) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 891794097059708948) (lf 155655)) (node (lf 1826971) (lf 864770297587728400) (lf 7748542346939895201862) (lf 1826971)) (node (lf 869299194305118368) (lf 7822284274044454305838) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 111057654505546) (lf 16577781959) (lf 16577781959))) (node (node (lf 92918464454789) (lf 3285391) (lf 990899676335603748) (lf 92918464454789)) (node (lf 57728185999399) (lf 864791188308672536) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 9150666042126304673878) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 747672311913824264) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244966473436856328) (lf 963877533110681628) (lf 990889780730806320) (lf 10035244966473436856328)) (node (lf 92487031301390908245950482) (lf 8855301932278463594524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960574963860) (lf 801722101760671764) (lf 120960574963860) (lf 120960574963860)) (node (lf 140753327849660) (lf 945832893064970252) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 8117459203021131530290) (lf 1269787)) (node (lf 31339638497305) (lf 9150666016837537234984) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 108864469516336) (lf 15101305045) (lf 15101305045)) (node (lf 3391763) (lf 846758097832935444) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597587) (lf 3490125) (lf 828753594659684388) (lf 1597587)) (node (lf 10805813393) (lf 8855446040869469945872) (lf 1062964968565866578) (lf 10805813393)) (node (lf 15369674949) (lf 954865381221548084) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 120954064461916) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3416479) (lf 7785480228) (lf 13624270987)) (node (lf 101166412513416) (lf 963886874261880856) (lf 101166412513416) (lf 101166412513416)) (node (lf 1974497) (lf 891787499385962504) (lf 1974497) (lf 1974497)) (node (lf 8121147447) (lf 74774575710216) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 12215148598) (lf 990895278289027120) (lf 14161191059)) (node (lf 29140480991253) (lf 105564391079976) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272597) (lf 105013293514772) (lf 6510272597) (lf 6510272597)) (node (lf 2056383) (lf 891789696731316236) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1117024659922944112) (lf 7453367412465659838520) (lf 1286173)) (node (lf 136352328261800) (lf 14630469684) (lf 136352328261800) (lf 136352328261800)) (node (lf 15101304993) (lf 945860937054306354) (lf 15101304993) (lf 15101304993)) (node (lf 3359007) (lf 747678909788897300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 108856349163556) (lf 10000375941)) (node (lf 10773132748219717271556) (lf 963862685005709336) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13356277897) (lf 9150449851752004452406) (lf 13356277897) (lf 13356277897)) (node (lf 131957302051044) (lf 7748263089678137262088) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771370446980) (lf 1116999919636250640) (lf 846767996390572070) (lf 85771370446980)) (node (lf 26941189349391) (lf 7084306414808068325404) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605361377491) (lf 76972189581324) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131065) (lf 8707745983091911983112) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980732527781374738436) (lf 16107462768) (lf 945866977925742640) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 864783491727261736) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072629275) (lf 115461539381284) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105569) (lf 8707691942095406694412) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 702640710196887568) (lf 7748515319844572790844) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 116561118134336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 105015977771068) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 81371645476884) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 97864319909924) (lf 13356032135)) (node (lf 100617059360903) (lf 16643981336) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480645) (lf 7896161339924160348238) (lf 7315480645) (lf 7315480645)) (node (lf 70926084186217) (lf 747672307484622856) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 123156241842200) (lf 6936777505910978658346) (lf 11745222791)) (node (lf 62125695688745) (lf 119857237147676) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820741) (lf 990868890211549196) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 6936642381429482881036) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 1116992774085738550) (lf 828760195756130354) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 9150449844055423057960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 105014769352746) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 8117477196528920117260) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939724) (lf 100065222246416) (lf 8707755023276515573828) (lf 8117414157133615939724)) (node (lf 532543) (lf 136353669906516) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 107759924928580) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 828743703081713684) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 8707773011286746021908) (lf 1138821)) (node (lf 8191210140627507527822) (lf 9150404794865009737744) (lf 990900776652734534) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 7896161322331974303790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642343) (lf 111058459811914) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 756683911430455428) (lf 3506545) (lf 108858631045156) (lf 756683911430455428)) (node (lf 57727649128485) (lf 963872580610506776) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197967) (lf 630578720997998600) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 765686710423339016) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 11274616867) (lf 846777889042399280) (lf 10805715085)) (node (lf 837769598262853778) (lf 8043735265026314502172) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 1056831) (lf 76973598867468) (lf 1056831) (lf 1056831))) (node (node (lf 3959644179) (lf 1080980471888609364) (lf 909824989048946738) (lf 3959644179)) (node (lf 66524816023593) (lf 105564793733166) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008927827197329564) (lf 120952655151152) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293461) (lf 945837291111481364) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 91266444738596) (lf 1409359877)) (node (lf 15100813457) (lf 10469212184) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1080969471201902644) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7785480287) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 828753594659766310) (lf 7453250302387237781643)) (node (lf 10994736881380318601250) (lf 1008923970718318616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131956429406352) (lf 990896930509520904) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130775) (lf 7748434226463977652232) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 13825761358) (lf 891820483057057840) (lf 14161240211)) (node (lf 33538930286613) (lf 119858042454056) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510272537) (lf 12818186276) (lf 6510272537) (lf 6510272537)) (node (lf 1958111) (lf 76972793659404) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 9663873040) (lf 8707746009480191049784) (lf 51129237020685)) (node (lf 67623924949035) (lf 105565330604086) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 882810542673657912) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 765693307493105684) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3391835) (lf 6979715108) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1116985074618007576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 630578722407284744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 1335320) (lf 8707745999584586399782) (lf 1140973575)) (node (lf 91277957943850287122137102) (lf 8043537106642709839900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 860285394758287372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477880) (lf 8707773004689676255240) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83418980840616371656237060) (lf 954870335063883822) (lf 111058459639856) (lf 83418980840616371656237060)) (node (lf 93696104730989123407757334) (lf 981877083783725096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 12818645028) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018049) (lf 846753702739410956) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638229) (lf 92368640737296) (lf 891816087292264508) (lf 103914654638229)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 891820491177246788) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 7305712375291212873748) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 909828284765110308) (lf 13745036271621)) (node (lf 8486285992611741450374) (lf 927837185984806936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315480589) (lf 8265105228598277226574) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242032) (lf 846751500763168776) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1187857) (lf 136350381572120) (lf 882798992432857130) (lf 1187857)) (node (lf 35737416572945) (lf 783712100559470620) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704818709) (lf 1062926485121654796) (lf 5704818709) (lf 5704818709)) (node (lf 16846266589) (lf 7748299120674179547148) (lf 16846266589) (lf 16846266589))) (node (node (lf 12282159239) (lf 963872585778118714) (lf 846774593460338738) (lf 12282159239)) (node (lf 35737953558581) (lf 7896161319033439420456) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 891817740988891178) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260681) (lf 945832894541742092) (lf 3260681) (lf 3260681))) (node (node (lf 270351) (lf 116557896908816) (lf 8707773037675025088580) (lf 270351)) (node (lf 1581247) (lf 123159932829786) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 945864779774967878) (lf 6778560549) (lf 6778560549)) (node (lf 3277117) (lf 7748479269057321205780) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 945837293393559572) (lf 1138823)) (node (lf 4362346525) (lf 9150449830861283524624) (lf 990902975675990090) (lf 4362346525)) (node (lf 614467) (lf 9150548926545760272430) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 1062964968028889170) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885902347) (lf 3277173) (lf 111057654333476) (lf 2885902347)) (node (lf 31339370061833) (lf 963875879145439256) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717199) (lf 860280996443275272) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 846751500763267080) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 92369915904040) (lf 945857082320945200) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 8855401011470265925660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 909832138022010900) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138689183988937637950) (lf 8707610877302113878028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1080981569252753494) (lf 990889781536456754) (lf 12550643867)) (node (lf 136902151184567) (lf 131953073193006) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 7785406512) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 81371645378580) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 846770192460890148) (lf 2483134469)) (node (lf 303139) (lf 1008892084880637976) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 981901273039798324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 630578717038575624) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 10939924496) (lf 91266444820518) (lf 1946296333)) (node (lf 129205167055019) (lf 1117012562409111576) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 74773770788872) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 801715508247674888) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 14362632278) (lf 1062957271447273520) (lf 15944596496403)) (node (lf 64325255864341) (lf 783718697629237288) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120868889) (lf 101161445556260) (lf 8120868889) (lf 8120868889)) (node (lf 8658034801) (lf 7231925394598193938444) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 864770297587499024) (lf 8117477220718175928376) (lf 85837127537679366701088780)) (node (lf 103916399648923) (lf 131953610063926) (lf 103916399648923) (lf 103916399648923)) (node (lf 942115) (lf 105015709335608) (lf 942115) (lf 942115)) (node (lf 3227941) (lf 846758097833033748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 846774590507466788) (lf 4765048839)) (node (lf 56628540203047) (lf 12482723864) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 8265096213702441074752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 107214597963800) (lf 7748542329347709157414) (lf 5301723143)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933445) (lf 882810539720867852) (lf 5704933445) (lf 5704933445)) (node (lf 17181909176) (lf 8707854069482969071624) (lf 17181909176) (lf 17181909176))) (node (node (lf 954848892909928580) (lf 116561319460916) (lf 115456506216496) (lf 954848892909928580)) (node (lf 101717107859607) (lf 8264961092519480180776) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 12818743332) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 7748515293456293724172) (lf 3187075) (lf 3187075))) (node (node (lf 121508719763613) (lf 7822176171160722800656) (lf 945859283626115132) (lf 121508719763613)) (node (lf 35738221977629) (lf 119860592590926) (lf 35738221977629) (lf 35738221977629)) (node (lf 1597603) (lf 945863686705791044) (lf 1597603) (lf 1597603)) (node (lf 3244337) (lf 801722104512135188) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 101162854842404) (lf 9739988966106397196292)) (node (lf 26940786663461) (lf 1116988373152940056) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628045) (lf 8855401042256591503444) (lf 7315628045) (lf 7315628045)) (node (lf 17248952557) (lf 945830694041714696) (lf 17248952557) (lf 17248952557))) (node (node (lf 18143082815497) (lf 10940022812) (lf 1062942977796407338) (lf 18143082815497)) (node (lf 11215908654132681310224) (lf 954848888547082268) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327672045589) (lf 76973599350796) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248919741) (lf 747674506507878412) (lf 17248919741) (lf 17248919741))) (node (node (lf 1677910037) (lf 1008911880586788928) (lf 7453367409167124955186) (lf 1677910037)) (node (lf 35737953558553) (lf 9150539916047970631720) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 93465468461098) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1062926485121990668) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 131951059927056) (lf 8707809066472044118084) (lf 1319067)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 108858631249990) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 846758101591228436) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 8707745989688981749780) (lf 286725)) (node (lf 1269911) (lf 8264925050528321617936) (lf 1062957271447568452) (lf 1269911)) (node (lf 96718788228421268019740704) (lf 954858784151732270) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912794663) (lf 945866985240674378) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454791) (lf 3178861) (lf 1062952873400696868) (lf 92918464454791)) (node (lf 26940786663433) (lf 123151745187864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 747672308155727880) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035244958226898321416) (lf 954852741669879836) (lf 891810587452260400) (lf 10035244958226898321416)) (node (lf 63225610018867) (lf 7822284264148849655836) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510330671253) (lf 765693306889125908) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754267373756) (lf 882782497342259212) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 2214797321) (lf 954876383787122766) (lf 882803391284674610) (lf 2214797321)) (node (lf 35737953542185) (lf 8265123222106065813544) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853205) (lf 103360468844592) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 81367081975828) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3375437) (lf 1062930883705405460) (lf 1335435)) (node (lf 4362346513) (lf 8265105194513416765456) (lf 990907373722501202) (lf 4362346513)) (node (lf 1728707) (lf 954863182198259764) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1062970471157170268) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3449251) (lf 120953259130916) (lf 11476770955)) (node (lf 12349415590) (lf 981897974504865816) (lf 12349415590) (lf 12349415590)) (node (lf 16175079631) (lf 882810539452432392) (lf 16175079631) (lf 16175079631)) (node (lf 13724918087123332661300) (lf 990866690986606600) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10134659219) (lf 11678277678) (lf 882808885621522480) (lf 10134659219)) (node (lf 33538661834789) (lf 11274715176) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951382) (lf 105013293416468) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105535) (lf 828739301008605196) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 1080987068958376032) (lf 846777891995222072) (lf 14698111115)) (node (lf 136352328261814) (lf 13825065012) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1004410480989077554) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 7453232284685629177876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 101158828245028) (lf 9463472261)) (node (lf 1400995) (lf 819747494782369816) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 1008926169741606964) (lf 14430036103) (lf 14430036103)) (node (lf 1639371844329750628) (lf 7231754255613330292744) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 702640716170477700) (lf 954870333050617872) (lf 801732000922091558) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 6420223628153316507676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 74774576095240) (lf 133605092925651) (lf 133605092925651)) (node (lf 8658034805) (lf 7748515291257270468616) (lf 8658034805) (lf 8658034805))) (node (node (lf 29139004465157) (lf 15033720928) (lf 108858631045168) (lf 29139004465157)) (node (lf 1499191) (lf 9150368779262130241576) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 108858027065380) (lf 1794139) (lf 1794139)) (node (lf 8657838145) (lf 7453313345080875483148) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 1116971880478343184) (lf 1062950674377801784) (lf 86322065875085)) (node (lf 138001260109995) (lf 131953878499386) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 882808887433527356) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 990873288056373268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 990889780730806308) (lf 13355835527)) (node (lf 127005338443943) (lf 14630469656) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 9150548936441364922432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 8117233999950018412552) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 117658683621400) (lf 846770192460939306) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 909832137485139980) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056411) (lf 666609713886167052) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 954870335600754742) (lf 7785480240) (lf 1237015)) (node (lf 135801968320663) (lf 8043645199630836695080) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 945860936248999974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 891789699013197836) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 9150341744470226436112) (lf 1062952873937961020) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 119860995244116) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1062957277017636932) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 7305739396888977145876) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 891794097865015316) (lf 155659)) (node (lf 1237135) (lf 954842291477315600) (lf 909835983359918150) (lf 1237135)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1062960575552520266) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907717) (lf 3375473) (lf 107759119400996) (lf 9731907717)) (node (lf 57727112241161) (lf 1008906378532012056) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 9150593986731289870426) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 8707610875103090622472) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 1008913529384468508) (lf 97863514603568) (lf 9731956877)) (node (lf 102816619585683) (lf 9150449837458353291292) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112082825364) (lf 860285395295158292) (lf 117112082825364) (lf 117112082825364)) (node (lf 1056891) (lf 990868890009763852) (lf 1056891) (lf 1056891))) (node (node (lf 1946378259) (lf 963886881576763476) (lf 891810589734125618) (lf 1946378259)) (node (lf 66524279119913) (lf 11677368366) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890928797) (lf 111063492804656) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178773) (lf 882786895388770324) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 846767993437601828) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 9150593946049359642640) (lf 1062970465587101788) (lf 12953329821)) (node (lf 14295801989) (lf 1080966172666970164) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 129755190755432) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3359103) (lf 129750157590564) (lf 11476885643)) (node (lf 12349415560) (lf 1008922871206674456) (lf 12349415560) (lf 12349415560)) (node (lf 1843345) (lf 909832137216704520) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 7231925392399170682888) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 12483584058) (lf 103361072824368) (lf 12013723795)) (node (lf 64324987412517) (lf 113260972589096) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885333) (lf 105014500835364) (lf 8120885333) (lf 8120885333)) (node (lf 2023663) (lf 909804095509233676) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069837) (lf 1117024662070427760) (lf 7748515317645549535288) (lf 51129237069837)) (node (lf 1531963) (lf 15033172020) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 105015306682418) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408159) (lf 765693303735009300) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3293529) (lf 111055640854564) (lf 13221601413)) (node (lf 10773348927599102173218) (lf 981877083783626776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1630345) (lf 7896161326730020814902) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999))) (node (node (lf 85771571798148) (lf 107212852920344) (lf 7305793449980110340134) (lf 85771571798148)) (node (lf 25841409253391) (lf 7600815248872875294748) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056162730178) (lf 860280996711710732) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121032761) (lf 882780301540491272) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980840616371656237074) (lf 16107724912) (lf 990902974870536240) (lf 83418980840616371656237074)) (node (lf 93694038668630720082395158) (lf 927833887449972776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 115455096930340) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105537) (lf 828739305035202572) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230797) (lf 7084252365015470014480) (lf 882808888037507132) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 117660629778496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 103361073111100) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 6789203541226405904404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 846777889042399268) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 95661001654296) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730061) (lf 8043735292514105196622) (lf 5033730061) (lf 5033730061)) (node (lf 62129722695729) (lf 74770012209160) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706439) (lf 123158389325848) (lf 7231925411090868355114) (lf 13892706439)) (node (lf 35737416622097) (lf 123155772080156) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852499029) (lf 76972793782284) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 7231790286609372577804) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1116999922186387510) (lf 7231970451485188653106) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7822347321140702724136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 860285396771553322) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 909804097522712588) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 102264245534736) (lf 7748542345840383574084) (lf 8117414155484147122316)) (node (lf 516155) (lf 123159664394326) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 909835989198389318) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 7231970434992514236436) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 909808496374530068) (lf 1204357)) (node (lf 1318945) (lf 7822284257551779889168) (lf 1062958370959196230) (lf 1318945)) (node (lf 1597507) (lf 8265096203806836424750) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 115461539561554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3539313) (lf 108859436351524) (lf 1138699)) (node (lf 31338833158153) (lf 1116994970222805016) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714439) (lf 860268901815189512) (lf 16040714439) (lf 16040714439)) (node (lf 1126035163082014898) (lf 8707628889501600137224) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10805715081) (lf 11275624488) (lf 882806686598234160) (lf 10805715081)) (node (lf 1089973376620322978) (lf 8265096193911231774748) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5839151175) (lf 882786897200971796) (lf 5839151175) (lf 5839151175)) (node (lf 1007735) (lf 747674507178983436) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 1117009268907638868) (lf 8117513246216660074546) (lf 6107389979)) (node (lf 66524816023577) (lf 113261375242286) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 12818645040) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 990873288056274964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 1062940778772611108) (lf 2483101701)) (node (lf 15101075617) (lf 85765396856856) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 1116998268757737524) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 129755190820972) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3473791) (lf 846767993437683750) (lf 1155085)) (node (lf 10994736874783047434250) (lf 1080981565829988376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 990866691188293640) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8117369107938839773192) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 13826023502) (lf 909834881834975280) (lf 14161436819)) (node (lf 64325524332597) (lf 123156577386536) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120885273) (lf 6375735332) (lf 8120885273) (lf 8120885273)) (node (lf 1958079) (lf 1062926485121531916) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 783705503086870544) (lf 882806689819557944) (lf 51131384569877)) (node (lf 67623924949019) (lf 113261912113206) (lf 67623924949019) (lf 67623924949019)) (node (lf 876647) (lf 891817741928415288) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 765693308298412052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 129749620228132) (lf 1006706695)) (node (lf 1368103) (lf 11677319192) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8265069192104676802624) (lf 6107553867) (lf 6107553867)) (node (lf 16175194347) (lf 666607514057605128) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 548888) (lf 882796794214907942) (lf 3154255887)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 860288693293219852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477880) (lf 945830695518486536) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 117108525670547) (lf 1008913530592428078) (lf 990907372917112880) (lf 117108525670547)) (node (lf 101717107957927) (lf 1008898681950601256) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 6980100132) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248952513) (lf 846753703544717324) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 6420223621556246741008) (lf 7748542341442337062972) (lf 121506840682645)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 891820484734795844) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 7453286327881157722132) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293829) (lf 3309923) (lf 990893079265738788) (lf 22541129293829)) (node (lf 8486322021408760414342) (lf 963865983540641816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628101) (lf 8265123242996786741326) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323209264) (lf 882780298319003656) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9346855575561) (lf 136352529055768) (lf 891806191687614506) (lf 9346855575561)) (node (lf 62126769446953) (lf 8264925057125391384604) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852433429) (lf 1062954524816015372) (lf 7852433429) (lf 7852433429)) (node (lf 16846266557) (lf 666609717644263436) (lf 16846266557) (lf 16846266557))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 8707709977384637136946) (lf 14429642887)) (node (lf 31339772813337) (lf 8043735271623384268840) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 909832139498405930) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 945832895347048460) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 117657408552976) (lf 909834884653596740) (lf 221199)) (node (lf 1564859) (lf 131956025983066) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 990900776048754758) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 8117414150532183326740) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 990873288862040084) (lf 1204359)) (node (lf 6509830173) (lf 7896161305839299887120) (lf 8707854105766852788298) (lf 6509830173)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 115461539659858) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033385995) (lf 3309941) (lf 1062960569982205988) (lf 5033385995)) (node (lf 57728186064937) (lf 1008911876090232856) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 105012487651336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316500) (lf 882780298319101960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570207763) (lf 963862690173468712) (lf 990893079265738800) (lf 5570207763)) (node (lf 33538930286643) (lf 8265123215508996046876) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 909808494965243924) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 765688905688498188) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1117010366271782998) (lf 990889782341763122) (lf 14698127515)) (node (lf 136901614297257) (lf 136351119769646) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843423) (lf 860288695843356722) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 747678905225494548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 93465468026916) (lf 4630618117)) (node (lf 319523) (lf 1080949679992307736) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1008922871206674484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 6124949611188743929864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 1062940778772693030) (lf 9887580933094851559428)) (node (lf 837765199679471754) (lf 1080987063388209176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 1062924286098399240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 828737105206640648) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 14362894422) (lf 107759924707376) (lf 29139004465171)) (node (lf 33538661720085) (lf 7084333443002902364200) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 105015977410596) (lf 8120967193) (lf 8120967193)) (node (lf 8658034785) (lf 801717706465624076) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 954842291477086224) (lf 8707773031077955321912) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 136351656640566) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 1062954527768805432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 882786895388868628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3178845) (lf 882803388063301668) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 12885426200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 8855392024062220468288) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 6936642379230459625480) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 105564055535640) (lf 909818391173873702) (lf 5301985295)) (node (lf 855780147877691534) (lf 10469408796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 882782499154460684) (lf 7852433491) (lf 7852433491)) (node (lf 8255332443) (lf 1062924286098735112) (lf 8255332443) (lf 8255332443))) (node (node (lf 116558702747794) (lf 123158389325876) (lf 120953259130928) (lf 116558702747794)) (node (lf 135802102669479) (lf 9150404808059149271080) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 7785406500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 8117450174931155845132) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 7895963147455695224848) (lf 990895279094595644) (lf 103914386137229)) (node (lf 1423172670715281460) (lf 123159127523406) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 8929278100447367282850) (lf 945863680263340100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326257) (lf 8707664924895688933396) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 882808885621522468) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 100059182432280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495245658788495372) (lf 8265123246295321624660) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 140753663541484) (lf 990866690986508296) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175837705) (lf 10469531676) (lf 1062942978333311018) (lf 26939175837705)) (node (lf 11216124835161333678120) (lf 1008892084880834588) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327135043605) (lf 105013292859412) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248788669) (lf 76969035464716) (lf 17248788669) (lf 17248788669))) (node (node (lf 1677910025) (lf 1080969474624847936) (lf 7748515314347014651954) (lf 1677910025)) (node (lf 66524816023607) (lf 8043744278822639026216) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839366271999406669852) (lf 105014769909802) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326221) (lf 76973599424524) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 136349106503696) (lf 945863681672626244) (lf 1319063)) (node (lf 96716463925156082222497824) (lf 136355548954736) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274567) (lf 1062958376529264710) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 7453367392674450538516) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 882786898610257940) (lf 548869)) (node (lf 1269903) (lf 8855220860888101011472) (lf 107759925002308) (lf 1269903)) (node (lf 106115557171361) (lf 1008901980485484590) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911047) (lf 990902975072010314) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907719) (lf 3244397) (lf 103361878130724) (lf 9731907719)) (node (lf 57727649128487) (lf 131948911951896) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 8855446079352376918102) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 6789149491433807593480) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244966473436872716) (lf 954870333855924252) (lf 909824986230177840) (lf 10035244966473436872716)) (node (lf 32439284424723) (lf 8043645193033766928412) (lf 32439284424723) (lf 32439284424723)) (node (lf 120960574963908) (lf 105013292957716) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153058959399813308) (lf 891789696731217932) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 3825410057) (lf 963883580894396494) (lf 7453376416366379712562) (lf 3825410057)) (node (lf 35737953542169) (lf 8855419032465845207080) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733455517) (lf 107764957872176) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490065) (lf 801722100888141844) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3391821) (lf 91262686642212) (lf 1597579)) (node (lf 6509830161) (lf 8855401004873196158992) (lf 990907374527807570) (lf 6509830161)) (node (lf 1613893) (lf 1008906378532012084) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1062970465587028060) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3187075) (lf 120954064437284) (lf 13624254603)) (node (lf 11342758024) (lf 1008919572671741976) (lf 11342758024) (lf 11342758024)) (node (lf 15101190289) (lf 882780300131205128) (lf 15101190289) (lf 15101190289)) (node (lf 2023543) (lf 74773770403848) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1335348) (lf 891816085010481200) (lf 10403094675)) (node (lf 33538661834773) (lf 100066832859176) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553853078) (lf 81370840555540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 846753699786522636) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1117015863829921888) (lf 846777892800528440) (lf 14698373275)) (node (lf 136351858475176) (lf 14227767348) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 891817741525762098) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 7748380189865518874644) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 103358119936036) (lf 10000343173)) (node (lf 1466531) (lf 864783491727163416) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 1080987063388209204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 7305541231908302716936) (lf 16175177963) (lf 16175177963))) (node (node (lf 79174300680324) (lf 1008913528579162128) (lf 828753597881057318) (lf 79174300680324)) (node (lf 1433647) (lf 756690502795198492) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 860268902083624972) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131113) (lf 8117450172732132589576) (lf 8121131113) (lf 8121131113))) (node (node (lf 46732801187861) (lf 15033172035) (lf 1062958370958917680) (lf 46732801187861)) (node (lf 31339772796967) (lf 819747494782468136) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 111063492804644) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105593) (lf 8117396131735627300876) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186389) (lf 6198808649475800924176) (lf 1062950674914705464) (lf 103914386186389)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 909830485197799484) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 81370840170516) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 97863514603556) (lf 11208417415)) (node (lf 100616656707719) (lf 15033171992) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 9150593972437638709312) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 666607518621007880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 117660831105048) (lf 93465468076074) (lf 11745222795)) (node (lf 35737416622121) (lf 116558702215196) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 909804096918732812) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 6567707499954620760076) (lf 2056379) (lf 2056379))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 129750157590576) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 105014501376038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 8707754992490189996044) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 95667175669776) (lf 7453376426261984362564) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 123159530176596) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1062957271447494724) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 7748461254658811691028) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 7748542319452104507412) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 1008885487811067920) (lf 945864780378947654) (lf 1564823)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 1062960569982378058) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520453) (lf 3457393) (lf 1062957271447273508) (lf 11342520453)) (node (lf 31339370061861) (lf 1080963973643681816) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893198023) (lf 9150666047623862812768) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 1080971123422527516) (lf 1062947375842476080) (lf 9731956873)) (node (lf 133603213631667) (lf 7822347314543632957468) (lf 133603213631667) (lf 133603213631667)) (node (lf 990909030104334484) (lf 801722103908155412) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056887) (lf 76972793561100) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 981901280086278228) (lf 891810590539431986) (lf 3959660571)) (node (lf 66524279119897) (lf 100067235512366) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101304989) (lf 115461539381296) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 891794094777729044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3408207) (lf 882796790993436708) (lf 1089541)) (node (lf 15100813469) (lf 9150666003643397701648) (lf 120954064535644) (lf 15100813469)) (node (lf 15369543813) (lf 954868679756480564) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 129749620686943) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3383707) (lf 765703199339659302) (lf 13624369291)) (node (lf 32438747488267) (lf 1080980466318344216) (lf 32438747488267) (lf 32438747488267)) (node (lf 1974417) (lf 945860934235734024) (lf 1974417) (lf 1974417)) (node (lf 16712130803) (lf 7305712368694143107080) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 12886237248) (lf 1062952873400696880) (lf 14161207443)) (node (lf 64324987412501) (lf 116559507521576) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167513) (lf 91265840758820) (lf 5839167513) (lf 5839167513)) (node (lf 2023647) (lf 945832893065068556) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569883) (lf 702640708586242064) (lf 8117450199120411656248) (lf 51131384569883)) (node (lf 33539064487979) (lf 16107044916) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062954527366152242) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 6567806583544469602324) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 115454224236580) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1008898681950502936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613961) (lf 8265096208204882935862) (lf 1613961) (lf 1613961)) (node (lf 7584211023) (lf 630578721601978376) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 92369915805720) (lf 7748515307749944885286) (lf 1171471)) (node (lf 61026049810471) (lf 7822176177757792567324) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 765688908842614796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950943288) (lf 891787499989942280) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840614172431630340) (lf 16644333688) (lf 111057654333488) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 954855485616848936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 120959097602084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018097) (lf 7305757406889440149516) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730843) (lf 7822122127965194256400) (lf 882808888842813500) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 119859653066816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 105015977869372) (lf 1892515) (lf 1892515)) (node (lf 3309867) (lf 6936777493816350752788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3539297) (lf 882806686598234148) (lf 1122313)) (node (lf 6715398561535624495238) (lf 819750793317302296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315628107) (lf 8265096221399022469198) (lf 7315628107) (lf 7315628107)) (node (lf 70926084153393) (lf 801715503818375176) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13892968591) (lf 131952334995480) (lf 801734199945347114) (lf 13892968591)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820693) (lf 105012756545548) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 7305577262904345001996) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 7453331380370105925682) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8043708250025619996712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 860288695306485802) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178761) (lf 8707773006888699510796) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 105562780467216) (lf 8117477227315245695044) (lf 8117414157133615890572)) (node (lf 516151) (lf 131955757547606) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 909835982755938374) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 7305757411287486660628) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 8117513229723985657876) (lf 1335429)) (node (lf 2214830105) (lf 8265006115321614434320) (lf 108859436630086) (lf 2214830105)) (node (lf 565315) (lf 8855392014166615818286) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 115455701016658) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885787659) (lf 3178869) (lf 945866977925742628) (lf 2885787659)) (node (lf 57728185999397) (lf 927847081589604376) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165199) (lf 666607518017028104) (lf 13893165199) (lf 13893165199)) (node (lf 66528306159701) (lf 801715503818473480) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 720655664502898824) (lf 11274838056) (lf 891813885987192880) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 8855392004271011168284) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5839052823) (lf 891817739512496148) (lf 5839052823) (lf 5839052823)) (node (lf 1007727) (lf 6936723446222775697420) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 1008923975214694486) (lf 945853785262669874) (lf 10537361555)) (node (lf 66524279021593) (lf 116559910174766) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 6980100144) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 81370840072212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 91267250044964) (lf 4630585349)) (node (lf 1008911880453062800) (lf 864776894657298456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736550504854511682) (lf 954876376337989684) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 129750157590623) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3506559) (lf 882796790993518630) (lf 15944059559947)) (node (lf 10994736881380117200906) (lf 1117010363385823256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 74773770526728) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 801715507442368520) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 990899676335603760) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 131952670539816) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967253) (lf 105015306240036) (lf 8120967253) (lf 8120967253)) (node (lf 1827007) (lf 76973598965772) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569869) (lf 79168327057424) (lf 891813888269008952) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 945860937456959544) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 801722100888240148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 7785021476) (lf 2617319431)) (node (lf 30239724216359) (lf 426008) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181295691) (lf 7896161332227578953792) (lf 7181295691) (lf 7181295691)) (node (lf 16175194343) (lf 666607514862911496) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 1597464) (lf 891803992664358950) (lf 5301739535)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 828739303625916428) (lf 1744981) (lf 1744981)) (node (lf 16712122552) (lf 945830696323792904) (lf 16712122552) (lf 16712122552))) (node (node (lf 117108525670533) (lf 1116999921649516590) (lf 115455700910128) (lf 117108525670533)) (node (lf 101717107957911) (lf 1080956277062271016) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 129755190755364) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248821441) (lf 7305793435686459179020) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 756683905725431824) (lf 909830485801779260) (lf 103914654638221)) (node (lf 35738222026781) (lf 116562057658446) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (node (lf 3178801) (lf 7748434233061047418900) (lf 3178801) (lf 3178801)))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 101162049536036) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 1008901980485435416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 9150593980134220103758) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132188991536) (lf 891787497707962376) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 26939175854093) (lf 756694358065217564) (lf 8707755008982864412714) (lf 26939175854093)) (node (lf 62125695639569) (lf 9150368772665060474908) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045637) (lf 1062926485121916940) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846135485) (lf 8707529812508821061644) (lf 16846135485) (lf 16846135485))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 846774594265645106) (lf 14429905047)) (node (lf 66524279136309) (lf 8265096200508301541416) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 945860936517435434) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 990868890815528972) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 119856431841296) (lf 8117513256112264724548) (lf 188431)) (node (lf 1564855) (lf 136354072559706) (lf 1564855) (lf 1564855)) (node (lf 15839568068) (lf 108858631045183) (lf 15839568068) (lf 15839568068)) (node (lf 3375425) (lf 846758100785922068) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 990873289667346452) (lf 1335431)) (node (lf 2214797329) (lf 8043735258429244735504) (lf 1062960569982451786) (lf 2214797329)) (node (lf 1614019) (lf 9150593962542034059310) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 115456506323026) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5033517067) (lf 3342709) (lf 111058459639844) (lf 5033517067)) (node (lf 57727649128457) (lf 1080969471201902616) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843407) (lf 74773166424072) (lf 1843407) (lf 1843407)) (node (lf 13724918087124272185396) (lf 891787497708060680) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 3422740499) (lf 1008898686447255592) (lf 101162049536048) (lf 3422740499)) (node (lf 31339638579237) (lf 9150566931048665137180) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 945860935041040404) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105591) (lf 765688909446594572) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 1062947375842918450) (lf 12550627475)) (node (lf 136902151184553) (lf 12214255668) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827035) (lf 846774592856358962) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 6567788569145960087572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 1062942977795899428) (lf 2483200005)) (node (lf 352291) (lf 1116978477548142616) (lf 352291) (lf 352291)) (node (lf 14430101703) (lf 1080980466318344244) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 6272523563778688778248) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 864780748316999696) (lf 91267250126886) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 1117015860944044056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 1062954524547579912) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 828737106011947016) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 14631067738) (lf 909835981346619440) (lf 29139004497941)) (node (lf 64325524299813) (lf 7822203205952626606120) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248956272724) (lf 107764957872164) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658034753) (lf 8707664920497642422284) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 963849490866044944) (lf 945857084602859576) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 105015709433912) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 891794094777827348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 891810587452260388) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 13825064984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 9150539929242110165056) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 7231790284410349322248) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 107215269134360) (lf 945847188998209574) (lf 9731956875)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 891817738975625228) (lf 5704933397) (lf 5704933397)) (node (lf 8255135803) (lf 74774576168968) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558232961156) (lf 878307492667850806) (lf 1062970465587003440) (lf 116558232961156)) (node (lf 135802102669463) (lf 7822257249148155150376) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 105014500917286) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 882782499758440460) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 8043537100045640073232) (lf 990895279899902012) (lf 121506572181645)) (node (lf 1423172670715232284) (lf 131955220676686) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1876069) (lf 990899676537126980) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 801722105317441556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098481635332) (lf 3260777) (lf 909830483788398628) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 105557411659800) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254454881517580) (lf 8855419056655101018196) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1990771) (lf 74773770305544) (lf 1990771) (lf 1990771))) (node (node (lf 26940249612301) (lf 107212853116956) (lf 828760191729549360) (lf 26940249612301)) (node (lf 91882494649641645491159056) (lf 1080949679992504348) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330785989) (lf 81370236092436) (lf 121510330785989) (lf 121510330785989)) (node (lf 15906611389) (lf 801717702841630732) (lf 15906611389) (lf 15906611389))) (node (node (lf 31337759285257) (lf 1116998271643877440) (lf 8117450195821876772914) (lf 31337759285257)) (node (lf 31339772715033) (lf 8265105207707556298792) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890978005) (lf 93466273767466) (lf 123709890978005) (lf 123709890978005)) (node (lf 3375377) (lf 1062926485658894348) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 783705503489703952) (lf 990899677141106756) (lf 1319055)) (node (lf 96718788228421268288241712) (lf 819750793317351470) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 1062958370959122502) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 7748515297854340235284) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p35600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cce38f87270e014bfe20b8041029e4bfc21444d18d2613425aecb5d26654cf6212841f0a194cee2d086bb0886149a99cc5a124a64c9c35d8526a1bf3eac86f84e721a94cde89e8fcb09ce456a268c13509a14cd6228848f088d312e2e6802104e90f361fa83cc8fa31fd43e84b5d98960e441bd8b5c98972dac1bf8c4aa6672a44529837915414cc609584d2a65f00640108092a65b4c94993532b808e056c994c01d01254c9e0308274a64b1834304873886170904185532385e2303a990c4250256134298fc6e707994c7621284d0a63717f402c861d00fe4c66440877590c21dd298bc0d505a50f3e1fa83cea62b0fd437383cea627066c0f553118c7602c416142e387f20b8a987c3f3045a102a986c5e50c394c2e11f809705614c2632f865d0bb93de628a85429ebb08fc04b82b6986b114424a844688271d5c2094c29985230d47ae846b1ef130d66148c3508d23d827b5c5e5085130d62378c299ede3dac23a8f5895133ee40c08e9894fb0ddc53e8a8918460e546144a8986f60e0c61a4a7d86ee2a2453e837d14fd4c1e393871d0db14c167468ea9050e3b72900c47108da4802981c23f013e0ada406c86110194c06941814e8f2721843c952ff901e1e563fa8794a5fb11d423b8e50a4a7183c92952fb828e06f297cc3f30eae08d420752f78eae08d420842d18ca20fc417880d505a14bd61f392f38e9a1042978c5950e82169a977c5e9006a4a4a976c7cb0f6d4bae34384f50236053c18587df0f194ba606687470e714b9e0c084f5029d4b9604f82b48fbf229c3ef4a0185d60bd450052e383024012970d08f0bd2424296fc13509a90d461f78350a5bb1dc440352db884201940778446a5b30d5492952d7814e118a96ac5a124b200b40cb8212a5a71fdc3e9c8af0fa54b462ca85a703764b3e43287a191561e82066c6e30dc21772064c0c900260332139c24304e54b360538464a4a7090c92952cb87e61d4c1cd8412a5930fcc20952c783ea041a962c1910aa11ba6053846689931ba42648564a587165411492c30b4e1ffc435c86d10d54b0e1148404a583012c03a802ca57f1b7c0ca83b6a57b16742c685aca577167c1fa86f10e714ae63498135062d4ade07181ef8462045a0f6c1ed03f607ba95ac32f09fa046c0a852b38bce0942958c60500b610f2957c27f255b093c955c07d25531ee43b8c8a90ee14a9e0258158a54b044406252a3809607740ac52a184761edc402887904a210a434d861c8db71b9c39c46d78db61c7c36b529f8e921c0294ec299049d4a6e3ad8804a5330a4c127529789f61a8a94ac23b0076094a949c23b25230cfc12948099012221e4508886a51f0cfc351528d8d7e05dc1b5481d903a229c3db528b8bae170c21852898be20d0c12952878d7e05dc292528582a24a0e3de879191161e42940c1f910a622ac3d6527b83fe07f4171872d06d9499e32d82e282c71b942b2415d82c600540ae47c988461f22408c07502b11f2631d80b108c91c8e37783ca800b001400187c880eb049c0928212800f033c07980d700e601d406a80f9000e20449338035006600bc066927b25023e1406380a7014a03340ee81df08921c8c33c84a11a660b8453947238c9618b431587050e461d2c24e84b2a5033e6493fc1dd03be1c2293dc0350bea4152939c7df114e225a408c037006a00c49328f0508923c4c78385e31021001e07c80d500e6035c07980cf000e49ec93348118bfa49bc9398810a4fb0fe4170527b805e031c053844914be2954385c5a30cc21272384c7090e3a1c2a93cc8790c391f26343830a8ed31da43e4481990c22062003c07501ae00d40188f13000e499293bc71b0cea22b4457888ca4eb229c40e475b8eb62042939c75b10f21b1c30e52719022229c43c4829912220a23e5c8a70f95207e409881e800f178401a8031006e3c14003800108923c1c2fe843b0d8e204445388790c3a17f4931483d90f2225c93647638ec620f2937c007000221ee2fe843a8ebf1d7c43d526d8c3a16dc34e48138ebe204a935c4491e5549a63638f36a4cf00dc01a9048a4cb00d40188f0e8f8b22a43e242dd87f20b72931c4491e0d49863e288a90f991f0e45387c2a4bf17fc30e525d8216496e434878591221e1292cc17102ea00b292bc17302de00b2208c3f308214956372819d0ac9494e03582748edb0f84116841088070fac201476b8ca21d042cb80d5044e169c43188690eda1dac4288785111e154408384730ce54946094831681170214045802c86ef4944929838f06ee2a2a929d25118960dd4550525187120dcc1c38a90a49f090c16a82bca49b14e429b852b156d46ee0fe820503d546ae8d591af08da46ea8d5c47108ee46aa8ded24d237a11e48d5524d88e611b48d9524b848600842e68276a48b07fc10381eaa4830d541d2424f8476093a187c2430b960c3c13b431d863a491492052499e723c0c1968f54a48b4924843831f22ed0c769228335063a0cc48355243a4860cd41989056a4930c8c19c905aa48f411c1969100a4834904922d24506520cfc82c5245a0f60c948b55243a08a0cfc8915241a0da45a419691a6a47f018c0338212a47b0bbc17c8a08a477013421852398096058291bc4db09d6405a91ad235246e00c401a8ee2a46f48d472a803b1c7148d60198039007e38ea919c2290801) (ReplayFast.packedGroup 6 0x16842619254a747038c93e53a18b1e4e429cfc74508054b3e9ab92cf037d4d2e3a2934b08054e7606b848a911f223c33a538f8e8a4e3a9cdc0452733029c0655397837e4b3c2d353958dca159a44ac80111294e4e11985aca72308bc2d6538f8722200a9c6c4b70a9d4e2e2d3938990d6224a9c3c82d0efd4e1632d927ca707198493e5337a19e4cda9bfc21926fd4e0608492e70ce94dfe05d81bf02164df63c287a4a6f71d8c4055369a4b604229acc28d20a5104e1f98412a6a710049a5c7ff10d6169a9a3c80d0f614d063e887b2a673448488a84791e494cd602e805f04254cb63b287b0a4bb49749ab531783f221d2975c1070ce64b9e3c48894a5cb006c04952d18bde4da2962c43f0a4d4b0e06b8108a56b196c16f52b3826a1a4c18c52a18bde4a82957c3f926b14a662119334a4db178c936476b8ada1daa170c24305c14a5e121932ca5270904975528f843a4b42944c035255d20f62f1883ca4f7090c99c5233a19e4d02900c03325cd3dae2f4929696bb17c49474b5987d64b0a522c59d26a5167e2cf934a9403165c9a348b787f22d6245ac473240122ce01b8f6a91630fc498b48af948a2d72456c2f7140122ae31492e49153165c96248a7840249ea43dc41910f5229601f9288914317c4949489b84764aca448c041256921b635886d090c31d1c38248598bce4a62125c23b049510161f58404856708fc15942b7847e0ada15ac23f0569116e20d845a8b4f16542d34437883210da21ec41908790d4e1f7835284bf08f412f425d847a0972169c3f105a50d3e1f7834e869b0fbc1a6425184760942126c23b04990ac611f82b084a708ec129480387d648ca200c3eb08010ffe1f583fe87fb0fac1fe44bd883a12f221cc419087110ee20c843a8973107425c44c1883a130225dc41d097515362cb854c8aa3165c2a8448b8b36122a3d5c8030f55200640188008fd7200c3f5478990061e220fcc86d03f11e9e43687a6905721b4415483590da20d23fac86d10b11e1e43687868f3b21b43ce400f8fea003a3eec7f50fb91f063fa87c08efb1fd43be47778fea1dda3b2c8610ec92136430884c8ef721843bd483f90c220fa447c891111d20ce44888329087229442141239156048a429c8ab10a5209e45588268fdf22ac3f74871915e21c23b3c8af0ecd21464578850905b22bc41647ed915e1fb23f1c8af0fc5222e445889a9097222c42547f391161fca410c8a110411f6e45087da8ef322843bc4849915221223ecc8a90fb11ed645387b48eb3229c3ac4839914e20e238dc8b50e3521de458871a90eb22dc38d487391661c6a438c8ad0e3516f643985bc8f6b21c42de47b390ee16f23d8c8750b7907e63d981f88f5f1ec40fc47ab8f6a07e23c5c7af03f11d9e3d581f882471e2c091400f8ece003a3b2c765001d1d863b0800e8ebb1d7400747598eb2003a948c23b0bd24a429bcc04f0a0a10c21dbc3ed076d153e2cb854e8a33166428c44898b361222246c59b091912fe20e84bea46f13cc91b5361883e4d829aec59f26b94d161fa934482c7167c0b14413846a104a993c243264d48ee20f923aa63f0fd498f5331884a4cc296cc60f25b14d5e11392f0a60718a498152d788464b5a96fc69325bd1ba621186e8a52b17b494a52bd845e4af295fc3ed257d4b3621192cca5631064958528b809a4a2a264c59f0991499e1fc92668e470fd439152558b12495216fc3f905bd0b961fc82e4893b168c24e42bd848a0af2160c24505810afe12282be8ac3167c2b04431883e10c2231c42308c511862118460a4a3091c928436987ee0da21b6c3f706d90dbe1fb836e899b109426643d187ea0f421e5c3f507950f261fa83c884eb090c13a4271848609c213bc24304ed0b0e12282c2a49f02a49274313848e0c4a18bc247062d135621284d4899f1094267426f848609ba294c5a10a51149e2d085268a4b1684292436787ee0d9a1b5c3f706d51db61fa876c8637091c18d4315848e0c5218cc24706310b1612282c4888f1084223446588461192233c42308cd134e21284d28a43168429045238b42148a206c3f30819103e1f9840e88170fcc20545ad8b3a16b22b4c59f0ad115962cf85648ac7167c2b145678b3e159a988c42126ad312e12293108bb7176c62552f5845a4bd2943c5a1250d4ae612392b8a51b0fdc9465377808e4ca40ac4799914a1e62170c26f04ea18241705375a4a611429b9c12b02c103ae16e80eb01c6024a3d6c7ad03f14dc602084288fcf22943f3536f80c6084a9b6d27306154dae32d867ca6d31a842149367901a227286fc11b25fd3e8e7d190dea6cb08b420853638f2622729b0c5f508614d7e32386490bb94d760d28162a6b701840358450a6b31ce416d8212a6af01ac3078446a6ab03ac073802c8853105c21453538b1616b29a8cfc5225606c479850cf89ba13d42788ffe9f4f1b942c4870489a310942684fa39f463e9c27e90ce9f4713a42728fa2a69f0fe40719266a69b13a48fb534b834a037c1095349843a21bc0de87a990061ea29a3c1950dbe12dc2a753458dce0f2a5acc2bb07952a2e29d85370a5a2aca32ac6570caa1772451c8a5114529165458b59148e0df45224b59872a0e0c5ac4a8b872e0e041c98a8aa687018402380929ee311ac23c8f70a683401c26f91fca67f407c90184e7244d)) (q (ReplayFast.packedGroup 6 0x32bc3ad8515086d37b66fc8d171a86369c6f885e702361a2426f824f097e36ae41f87be9a370fd41fb831b041e1cc4a668d1b083602646f68dab1aea37e46b98d431b4e179c11f8629049e149c3db931d0f6a1a246f84dab88360fd41fb831b041e1cc464c8c9b1972328411d86290bce149c127931d0f6e36ac6574ded88360fd41fb831b041e1cc46928cfd1a0634342f3823b0c52149c127931d0f6e347c6d5c6890f6935d602c83f507ee0c6c6ba8d311a6e08fc08d875903021dbc03f4d7580b20fd41fb831b047635d43ad8759087a047408d8da98a264c746d54d758f6e5204127832b0bce36b268dcd1b1bda35d46568d471b52106411f809700b20cac08d8765290153366778cc719be334c6728c911992333420c82410656046c02c809f11361d963b287bea9970fdc1fc94c98c1e01ac13b54c5a98a531e36686cb1c6153166dd86c71b7d530e1fb83f92983118423194bf8b92006c13b54bd8c5e1ba2a5dc01b018952e624787c8a96f4f1412954b58bfa10daa59c5530dd152c636384f50d4152be1fa83f7295b04d4349831aa957221c32254a987ea0fe4a4e54a787ea0fe49e554a58d0e046ca52830b0fc21f7c3c98897029e0e5435054a586fa0dec0a793630d4134b60ee83e8968f2d1c6964d6983be05726b3c02302bd35862f0866d0c412d1e5a38d611ace0cb46b447798ef21eeaa51c3f707e60e92a50c1df2471359e6b387250e6235a4368949f8d8e2ec2a4ec0a50579526e0a792831135526636183a4a92317f4a47c0590879523601f814f250609426b2c5fd2619358e3448d01824212f25a5c12b02bd2d1e5a3827907ea0fdc1f992b9285635946808d6909d20d0c01f85f104a21ef444594910d860e9453e8d62968f2d2c6b0948d168d308e12986a117ff222c3de4b4b9a5a0fdc1f9948f168f0fdc5a583f318462d1c1fc8bfe9abf524c1d14bff9abe2ffa5a5c3f707e60e845a554978d0e1a82a48c3f507ee0c5433f86a11ad12d2ea4883f31ac62d2c1bc837f14fd2d2e521837b169552561fb83f30741524e39287310da15246696948d1ac20fdc1f9948f863e0e846b14d5f85ce357aa46c3f507ee50ac6808d69068634b2a45c3f707f25226030826ea8671944a1954878e86089417c93b2a90b091412182dea9071d3c33e468d8d221a32a40c03f04951dae178876aa8ff02ec10c81bea7c303749f0547d8e3e1cb433e547b806a0a542f8833928f301fc9548250a8ef069c3788564a8eb1d1c36a547381be0384016458d8b1a51c63a89390a74f4e9c202546f8d7a0dbaa36c22727f951ae356816d06a551a6118945f873e517aa33c2e327921c843b654658fde21daa31d1631dba0a448545461852a414aa2fc75325915176a2e829d051e42a2a2ed055052e458aa2dd45b28ba41dc148911ea8bb0a7c14c9044a8b73a6475e82931ce14b060528245258151665dd94578706059c3558352a8ab51548e286cb2461515636386cd238d514e3f3834ca43b05dc29451ef8b920b0a099cc29116a47bc23c921c825f04cc0978212a8a3130c290544f8022006c065544d87ea066c109436183360f3a187c30f06c14d9e9b3869ca83f05b4a0f544b88960ab2a24c1d300e9511e05294458c620b029f7c3e527dd4e7e114939ea887066c98f47d38b1e08bc98942d1844a0b443a187d30fee1012963c2190f0e1e9c9635441a4b6041a975c741044e4baa3d7c7af020d50fe113859502121dfc0bd8766a87b130c29247a3831e0fb410c87a3037203dc07e878b0f3206223d1c7a30f3e1e643b380f9031150bea1781a1062550ee1aa82a6a8431984a10543985ba08341b7542fa57250bc18a54378c720b0aa1ac13f042e06f2a19c2f10ce550c61968eaaa85f1a442b2542d906621a295fc303257d50ae0948312a85305dc293542785ee2ce2a12d35505c5508e21284230ac5508607782e2a83f1ab41a8541d803a0562a0dc7ab106d50663c18188a82f0e64964871f0e425042a0ac14703854da603b9368a8271d7c2de541184c20b8c106836ca777130c943538381de4e0a09ec13d2775503e3af8806a81b01349b053df87ea4f7aa05c047266a00b2a04c047280f4cd4049534b84524d2aa02c12902bd4f3e9e7848aa80705040dd540190a621929ffc7a70ffd4ff606b8106a78b4f1421452eb8c9e035c97553fb83fe10429fcc26b061a00b2045c1970332022a9fbc0c125a94fd60cb819900594fce11892f286c30d8418b47af8f0a1eba9f8c853105d4fbe0cd9314a7d308bc2c793e8a7db3cc479484691e594fae416848aa7d31d2c2d653e788da44ea9f2c6b70e714f8e22a93e18ca6122a9efc6eb079a1a363468738a7bb08b49edc75508214f6630e93d78ebe1ee29ead3d508ee11c489a53d5a26e11b48a653d38dca160438353d181aa194497553cfa70e041a9e6c729079d4f2e31882bea7930b74171865d05854f1e3a582350b591e0e3cc8782a78b1f0440753c38fa61dfa9e0c5810b594efe36f84550aa14ef606e848ca77706340de53b985f24d2a9cec64f27394ede17680d527654ed602580c4a767100c9d3810686231bac0cf831107a14ec644a8672a6fb06fc9be8106a75f018413952c7a58e06fa9d6c19d0acd4b3e327848a8cef087496746718cee1c4433853ab843a169a9d4c74308054e9e3c387fea74b) (q (ReplayFast.packedGroup 6 0x172423a847908d638846778e09008a029c08886e9005a03142a981df026d21ee5498d5b1ef221ec6528de529160a8c13c8d871b6619b418f8ab7049921eea65804310f632fc6fe948b054609e46de831f11361ee43af8ca98d9a359243dc0431ef211ac6488d8d10f6189c64d948b054635ac6b7866d063e09e455b825290f711ac64885bd0cfe1a2443d4c9180863de4656948b04f2345a43dc3f707f221ec13c826f04e2522c00d85c9195e119c2a98475196521ee02183f707f221ec657824f0f7e2034214847508f2135c6598e05192121ee0218f7907ee0fe403082770b92093c3dc875f0c3619b46c7847508f23644a598cd08b7b11ac02184171ef209042de87b310261f0443d8279049d21eea6583f707f209bc138948b00a6006c2e48ca9195a1194242887a9ef3532c1fb83f90bf217f413b806119512a4e54982991ab52a4ea658a929b17010ca65824f0f7e1ee43ba880d0ebe10a47bc866d1b153de61fb83f90c3618842fc827700a614ec03f4e058aa6029c2698467003a172413b4ded806e17f402c88190eea203421e807f0a5e10a23b9c5fd00b200d43b94dbb806a203c6dbc7c1049d36ae23c846b049e17f402c87b70f7e1ee43ad87750ebe21ec03f807d0c36087c06b866d0cce4f3a6d4c0350bfa01641fb83f30ede1edc43c807f113618741c786c3074a36f26c6c3f507f2346e31d80b10589345e12787b91b1a1d7c680c66d0c352a4e6f48e011ab6010c5494abb87ee0fcc40788070eee1f043af807f113618741c786c3074a36fa549c5fd00b21dce12787b70f7e1ee43ad87750ebe10f403f85350c3901265a394cb07ea0fdc1fc80490b7e177c2e085c30bea09c413b827900a6006c00e8061058a0c6c55d842b0ee638047188db11ab638d46be84190bfa090401a8627049e1edc3ad87b5087a1a24289931d1c391dce1fa83f706360fe416287731b4e34dc6d68d6d1b5e10642fe823b006a189c12787b70eb61ed421e86851b511dce1fa83f70636083c392873104821a1c29386d1263a34043b98a9309ba37c23b9c6c707ea0fe416285fd0ee618746988c9510f134063438df91aa6385401a832d0a2a137409082511b5612f2651c035065a226a64ac5fd08321d6c3da887b0c52189c24284651c192aee6618cbf195232e464c8c9b1942189c20c85fd0d8e08ec34394130c392ade9eb861a952b189c3da47738bfa187444187c107ee0fcc01a931b1136061c1968772952737e46a18da71c0200d4343832d0d8e1a845ff889a952300542184773874a3672356c7590f6e0942125c5cb063501265a394cb041e0fd439283f70e620fe41f98049089e149c125826f04e25254029801b003a17242e585f90db20b1418d88af1ade36746da8dbb19461dcc6db94cd0d121ab23b9c5031a2236fc08d832f01724d8c90046ad8832135c21e881b102e1d8c3568d110a0634046db46ad847e0fd41fc8033023606040078a93055e29d2125cb470092113c26b827915761ab41258c951972330c2fe85e30d8e187443c887f1072222c05c8ca1295e32bc28a811d0d0a12f205cc5e3065e02e2125c049157609e426b80592926092c6928d2b0bfa178c363861d10f21d6c21e85151a3e52bc68686871bd9092e02c827909ae0fdc1f98033030201fc3b987911096092c1d28e3103020fdc1f994c51b763de41bb8e15240252bc08d8dac849709e401981811a365344a578db10496356a422c4bd0fd71d8c40b476b8bce4f6444d46ad84f22d1ca658ca9168e532c68b8181006637e4398820f0a4e135c39283f707e61b4470085e30d8e2adc5488aa10d5a05b43b584b5295e14646d38845065e1faca52946a8ed7345c0c08e010d8e0fd454a83f914f6178c01984d71be2142c08e86850d3a20f444e88991072162c3ba875f157e020c31084bf032a1b7c3b54abb8092113c26b94cb26f2140ca678abb1bf238046f885e30d8e1a1434e82792996227c3e08d4307ea0fdc01a889b065a50ac6d34ded8bc6187443f8c8591161a7255dc2010e4a16b4104872b0aca1cc436894cb041e149c55d8e211c2a145464287250e621b441fb83f31bd92aee02c87250e621b4413c94cb041e149c1fb83f30bfa2aec70e8515087a1d6c43c8ded07f20fcc30f8c1b18ca0bbca4d4abb8bfa178c363861d10f21d6c43d843d090a1454a618e0508aa2aec2998c8ca99f080439285ad04121cac2b287310da2083c29394cea9a717c41968250a9a3016403f876f0eb617f468d843d0a2a3872a67cca91972330c6598caf0d8e1454642cc890ada3212a66cdb50a2a36daa4dcab71912319464281870e8a15b45ac4ded874a5312512c5350a7a2892516ca29138a14cc5164d75a552093a68dc5e30d8e4c6a674c24f0f721d7ca4c861c99bf166c06e81f895570e846dd4765830201fa125c11b0656526a05cc68729610126a65820f07ea0fdc39883f9086200440098015005e013c024804d04de09dc13c85c90b9617e41628d1b08ca119c24284a30a8a149c98e80b9198e33a466f8c910302145426f8aaa81731cc41078527263a0fd41fb831b1bda106405c8d25192a33f46818d0d1a3e179c02c823b012e04843b2824e8173106498e83f507ee0c6c05c80971aea328464c832b049502e620c931d193635dc6ba851509be02e450e424b8832025c1258d750f6e) (ReplayFast.packedGroup 6 0x351c6968cfc9a8f33246a38d91113a356c343832f1a9d36463c98d5b07ea0fcc44881ab07d1353e2f786a29a97154c2314d4787ea0fcc2758d4f03c60fa26a1c3710e4a0fdc39883f30daa29f265cc44d1a851da63b4880e8e6f32e439b8cc895e71d643c64737a95e0fd41fb831328560c540118af31a9634fc67e84e70e560fd439b872507e60fa40f192551a9e143c38094bd1a8e151c5f24af387ea17441fc82c51a62356c6a58d3f19fa139c0248d3d06822bcc6c7c2c91a652bce1fa83f907e630146008c030a1e0f5c2c88af29b1b1f0c12e4cb9997217cc6c5c5f11bd135f600a8023018d349600d80c69a3f005468bc023018933465ae8bff252132e66be80431aca52bc0248cb906e209f468b8d1f1a563344272868504a21ef44458d249a2f32e46be84f30092010c13e83371a2d3496a6386a0997335f46b28cb91b1a349402194af1c2a38c41a18d8b04a13636024827b04f20fdc1f983a11b0535f66b294af0092376c689803f1afa37a46c5825104f6361a6c5c68509d204743db87bf0f7a20e43c9888b097a053c29a86a09afb0d0c6f44d7789d235ce34286a29ad714d425e4d6587ea0fdca154d0784f609f46c14cb987ea0fdca158d65295e32e468f84db008610a440787c110b2341a65ccd65008601241408d7311361efc4068cb919f2010c024828111361efc4068d6b1aee0fd41fb83f9014a0b142e883149aef52bc6bb84e7085135ae02180490502226ca578e1d009217fc1fa83f7023a139c18a867f1ad535ce6b28043009217fca5783f507ee0fe41a18313062a0464011867f0ba20b1467c8d7d1c3a139c6b588591b3135ae20b8049047a1edc41c87b5097e189c31485451c6a52f47084d6587ea0fdc6b2942b1bd20d0c6894d65a95e376c20e8cdb009217fc140823d07ea0fdc1fc831328560c546f481190046344c33f85d1007e13a4162889b1ae21edc41c87b5097e189c31485451bca52f46eb4d5f8592361a6abc5fd0c35344617882f914e1334619c83431a21330e0c3947a997f07740654cb989fa10a2652c043278a093a64ec03708524b7403e4c9b8bde0ce464cc0431a2d1ec640c87b0992b18a49a0930299231b0c9864b4793d22e341768ba2857b0fd41fb83f9057e52fc15e424b8eea21ea024c04904962d1c2f385e51a7d2d1e6f085f31aa5092e024824b168d1e2e3f3878a98170fe41f98abb96460bb45954aab83c2056a374c2f905e2302a30cc62f2599092e12586190dd12a4e27e90de8dd31c9439886e90da2528a43dc05900fd1ba639287310da653145d84697807e05fc14a94788c3332cc34b86191bd11a5e65983f707e61a5c69b86e91a722a4c64c80371ab61a1c1948d3d0dfe353c27b84291016222ca4c869c8dd30c8c6ad46978d2e1ba4192831f10f52a4e151948a90f721ec02194cb1c0238c46e78dbf0bfa52541518cc300b22aec21486ff09d638a243dc279291609e41fb83f315560a4c14c8c9c8dd332cc6d84697808632cca65832d067236746d38dad292a09e46c088590f7e1ee4406875f08521a6c6b2424b90f6092c65986190d2e354c1968dac8d2f32cca6583f707e61a5c6a18d571a6e1a1c1918c951a72326464d82791abd1a5e65994cb07ee0fe419680431b4e33446d746199a7e16f61968da2849721eca65824b1ba6378469f8de50bfa16f46528299006a32e412845bda996374c2fe948b054609e46c38db30cda1b2412693d70c31092e43d94cb04961a1c37486971a8637f42de82991b1516f6a658dfd08d616f464886271b1a35ca34bc6e90d2e355c0218a93197e522c15182791b7a09443648ca18f721d7c6b24a93808617f43438241082e016414c8da91b761d6c3da8429087613dc272848508ae389470c8e0d0aa6530a34bc6e90bfa1a1c120841707ea0fdc1fc8697192a326402c8c9b04f209bc138801b0b920b14698862708d61ec46a388191526119264dc5fd0482105c2358d471b1a34c43138ded0f61325639a87250e620fe41f9948b054619f46998d390da619b43648c2118d202441768a2e8d2f1a1c1fa83f707f21a5c13c829904de09c4a4585bd0036172431382c519351ba618086e8849721ec64a8d531b5a010ca57824b1942385264ad4cb192a350c6d38043295e092c6f88ca184f235aa64acca1295e092c13c8c951aae38640218d6b89ca345e9e28250992b092c13c94af0bfa105c1fa83f707f21a5c6a5868509ca325413b85c90b960c6c0118129058a33f46988041047e189c9a38428992b105c1fa83f707f2014c00d801d00c20c6c64c85d111660b144028d31047e3252125c3f507ee0fe41378271003a092a34bc043047617f420b825125421efc3dc880d0ebe10a46b2861b0d2e19043da487b90f6345c7184cb98f721d7c30d866d1b0d3286a6583f707f2368c6d38d371b5e010c650826f04f232e444d4d17a9960fdc1fc8e011bd232cc69b8daf00863346650826f04f2093c65cc2790bfa1ee43af861b0cda3602650c04300c2328414c8daa99670fd41fb83f9195f0c5418985cb195b007413b487b860221ec6f086e98dd232e4a658df900b2354c0218e2d07ee0fe46ca8291049e1edc3df875b0eea01f407980fd08d633bc70480a7195a09dc00880c6995b17242fc92cd1527121421d46e99c5a0fdc1fc924b0486083c104806104ee)))) (q (q (ReplayFast.packedGroup 6 0xf3aa9ac44f054d2bce5798150aa67128c331553183f6081c08b5223a412488c2368f7eaa5f0f3c1b081a3019554b639487210e0554ae0888045018d54a611581e4aa4f124496655258d0e4b42a91c2c705ae22ac81f55198b8216fca8c55218456045aa63c11b298d547e97b8b34aa3b0bcc5e9551b85e2186aa8cc2d704e6006c16055178e520f2c1e682d7015a0b02a8ac5c30b7e0d546a7801d06350b1612082c49a0700ec6814c95883632529fcc24727f14f4617893d0a76708949d94e19852238626bbc3411aed0abe19682ae8d2f0cdc34b430f80ce0c3a9dbc225276d4a5ea459296a5270cbc949550faa1e22ea644c4f12a0d2a2e5458c88a9c7089ca7154d18ade5342a4dc5e72935544e01d824ea6db00fc9b653e38bca4dc205cc32f01711b6e1fa86da9a0317fc6804cdf87e2337a168c2f905a14efe06e93e2832b06549df53b9844e4ee2a88c75525914a7601a929c998f010c66348b78dde22da459c74b1489105e20b88b2915708fc45548a584762292401c7451005543e1748914aa1b516c147829d1cfd542e04b8627056954262798428aa0f17bc21455058aa6119aa14c6bf2851540e3558350aa030294050927ca9ff169ca16848ca9fb008c00a811303b20312a7dc33706763a0aa7cc72d0e521a5432a54f78e6a1cb42d081750a4e53d60328212a9e701bca2d946185360a84a3054f184560384109528582364a12a77c5ff04b953b6a76832d06564032a76cfd30686463aa75d4eb23420d0c7ed54eb865a0cac8114d079a0e0122a74c68d0631539e2d180e50425239e12184210c1e0332472c8e511ce17724d3c21b044a08844d7499d933a14cc4d34b19947e050c58c524da49a539c617813f1531539e0a3814114fd493651b8af902862c12644d24d157e49342978c88a9cb18ec058858908cd538e17880d528824d5a5acc74516b1538606b864f0919537e057855908cd537605282c2a9b71c843948700a9b31d1c36854d78ada4d5aa6acb2f00ee27ca714c64f1c5153460c881bea99f08740de41bf843a06faa66c2f913f1531e343830aa98714546b15285807e4a14128536d866e094205cc11b0d0e4db405c52ed8476229497688aaa97f20643df4a2d806a179c51688830f824a72a5bc3e50e0952c60948160a8f74a0ca3d54af86aa4942a52c4e90d41526e14c8250a93314cc61c478f8ee21e3aa3dc03f029d328e14c8ca2a8f32eac5d6856f15b951ae1519326a8cb12bc064541b83ba48e2a09c77710353816a098e051509504e298853d15051a76363869ca81f225c34e525d844e497254ac23f0bc22a529f6c31707a14f66a07930ca7ab008c0ac528980ae4a229e7cb35166214cc52053c5825205629b1c03b10b14a869508806a68f011c994815ea68317fc02b828d04b94a762f3929ca607179c12753018c620b0a96fd41b09150b1620d82c502421d8296ed31108a1151e0279360858b151c16252a18ebe185a92ac129063133362f98ccca4971d6c41c84bd097616dc22a8436a43b016c302843a98d731c429a8c6a8ec31d8c3b04a918b862a4286fc5f526f13f062e884d49ef31c442d34e3585f238d27aed3630d45389671285a69c6b1d0c3278225111f223c2024e298e824d5c712d3890ce9387636f9465257d223e44787fc9c3300c407e8e159aea020a708c12b09a9381629a8c409c0304ac2674dfd884a4b7a6fcc34304a137c631784609bdb1bc40d383ce800b17bc44b889d0fbe203400284289bc34f549f64dd39dca3f042368fbc9b9f090c1524dbf8e9e1b6236dc7490db534062f286cd05161872516c29f1a0128965128a2c9ad7178ca58483f8f2620fc6b5814e8fdf016c12e43b78fde0eda6decdbd065a0cbc72a4dbd9cb20d0c7374dbb87720d541894db38d8e14fa6d7c6e50ac136ae318864a9b5318bc2324da78b9209ca6cec63b08cd36469eb824e9b1f0a7c82b4d8b8b7219126b6c5fd1abf016421d4d5b8c4e3d726a7c35504e9351e37387029a7b17f430e4d378612093a686c355062d340e980929499eb1afc90e4ccd8086094a3e9c3e50fa5331e01d80351c891f1e3ed87c69857012c0b087c58046032a3d9c27b049d0c263e287b884b3154c998423d98020c2411e873704b2135c356c5f3008652da12cc2591a1a0d0c6d84309847a135c6008d131b1637a401f87371b460cac12987bd1116096e34386a2847b300411e825a855f17c4343825106161f7c3db425b99b61cdc6d18d1306560fe412d8c05295235c46af804884b7344c27a8de8847b300439b82af198e13cc39b8cd3047a333408d832b0be6010c20b804907ea0fdc1fc8c2518563014184825704a21edc3e0825a8c4711ac67a423d82360cac279823c860f1d9c3fb423d80920fd41fb83f9184a30ac11e8c04855f0abc27984f11a550abea5482af1a0652a46b6832b174d0abe1578d0d1b620d0c6c0804907f20b2460242af84b2188c02483f507f22f045cb8307047b0abc11e4259865a0cac695423d8be6010c20b823d04ae0964356462387ee2eda162c1210d1212fa12dc049047a0fd41fc825b04b21ecc3ac8623012a0b1267ecba117460f5c56e4cc98be6010c19e94b698031cdc67e8d3d1a6e30041948d5a98030fd467e8d3d0e6e34dc66494a91a620ebc02483f91b1e300267ec7371a6e34fc66483f507e6) (ReplayFast.packedGroup 6 0xcb479f55d9ac0a550c592951d0e5a290409f9559074e2ce4ab495d90d3655d459755d99672290429a8b3102ee57640ae93c70a021492b04c53d16695816b02952c8cef0f4c394872113a62cd41f18701165215ac33b56078e521ccc390872d2b8a4abab02c3e72a3919de0c78676aa970bdcad49545284d550eaa58ac28f8f1f1c59b89fb05d22e6aa8ed543166e54744fd5603a6224b6c16e5601991e2b04645c53319150a0e14e8283206557fe20984b2abfb0e5c54f4e6b80ce09d214dc29b050639aaafdc05b29dd42561978f829f1f42547c7832f20bd57e69c884b2abef029c063509da5660dba847d08f1e2211b484e55e9abd22b04641cc830a72323aafacaa118ce14e462f55abab565522af9c04d2b8557c60358272abdf39ac1438e7eab8b019cae255ed8cda3e62acdc0e72b3557ae6de8e82aaeb1ca43909574abd3579c55e8537155d579e29e853b19015796623853d150d56c610395b105b9578e1dd8318abc329e429e8c1cabbf14f44e155dd936e283caedc53d17615766811866d2049575e29e8bfcabab1c8439686d8aa1b53cca86477b8ef655645fe8a690a762fa4ae9c42b0bed5746a1483a6ab6f113429355b5889a50a2ad5c2770022019cad554bb802252eaad9d35b04e956aeae194e68f9f2fa429c8bf88ef71dec3e75553964a0bd45d15519870e2caa3e7c7210e5a56dcaa98413259207f43e7844d0db2149c81e95ab071e54623e7d5530e4255cc20982ad2ade1f3aaa9d5b70e421cb4aa986d92b660a9404895caab6756ccad35553855a56d4aa955cbaabe5604ac9826106ea0e1c5d9555396562c941c395a68ef754b43bd9552ab7b27e417b8b34ab5f0e9cacbd4292a4740f4982951994ce4f8e2988a62a60b14f429a8beca07f0cbc814503d94d62fec5f8c53317e140d61788c95aa8a26ca3bdd5c10ef51f5e59787cd85ee27ca3b4c76927c51dee20383fb0b8216fc3bd8279054e1f3407995490946198ca9382c705ae0bec3eb87cb192a19b481e88ab21353256a91909c8f9b1dec153839f0732101c1b885c30b82177c2df95570f9a198c13b95612b7a126424880110036568c16080c7192a19b484d84731e1d32568549069207e42743098241060a0c0c64a47cd8ef6101c1cc82a704f20fec2e182c705ae0b6cad190350cda39fc833903d260a3c3c07e950b05f61f643e653059cfe345c7cb818114ae0cbc85550358b860e6420382a705b6568c16b8661058e09e41fd8e8120d240fc25990351e2203f44f489eb05f60c0c3eb87cb261540d606481e3278d1dee3bd87cf8b8216fc33184a30f8f565c17582f713cd1dee20383fb0b820b1c33087cf0f8e19b473f9033050a1decaa4954107c653723bdca41164a19b420385c10ef6274c81e80fd1e1e345ca6e8f9707c204fc56147c7a1523a0481a93050bfe015c52087c701e603f47888d172b5d1f3e33082c70b821cd439987210e5a546416d95cb0cda39fc81e877b2a92549c84d846b211a10bc36895c3074e0d6c109477b8cda56a40c08f971a2e3c3c07e8031012e542c3e7877b017a06ac25995cf91660572ae5c2c70b8242a4740829f2b9e03ccaa482fb2a4e572c3eb55cfa1520a7c52089d301fa3c440c08f991a2f012c68b55cd94aa0bac520526185d62e3212ed26104b91f1e12e87c705f557161ad8274ab2f274c1788b22aaa7554cacb8091054e17042df87210e5a128c33182612b89572e84e87cb2a45554e390872d2aa55726239848aab8f1c8439695c58da20e92ae1c0a30396032aacbd5972b83113c2fb5597aabe550c1538261074a1b0cacb55bf93660bc452a55bd971e0bc44f555bb94ba0bbc52a4c9d80b23272adccbd505de2e72adbd0790cda41daadac29b2a1956ceab89543095a14f45e882f5166956bead78f98ab630efc05693c8ab5f060474055adab122ff2ac3cedf09661ca43909586ab57295c29e8bacab5326cc17b8a40ab4b56948d855a794820bd452e55a588f23d22ad1c7350e660c5c18a83bb025a084aad0c09508c9567e0f0815cab3b14f45cc559b814a0b72accc1e329b5565e390872d2b2b1b44ab6559394ba0be44d9559188f23df2ac7c3e30631509ea1389fcab1b563417782f51645563659582eb1725516612a826128b1562e29a8beeab132fe429e8a68ab0f1a6caba8be8ab0b04fc0e155838e6a1ccc0ee8810aaaf55945d886612aad56064f482f9174555fe4f982f9179555f62c880c8aa935524abdc20d022d55e629e8bf8aaef4c6403e55758b161c02ab9c231259155c65ea82f5167155be33084b2aadb2f54ab5c2f913f955a659a853d1481559e1c489fcaacb27f4ab1c2f11739555e1e989fd14d62ef45f081670b360f9c1f18af12aae2f1aab0cb8d05e227a268bc1dd1a2e0562aafd55f05e20bbc4f7555f97260be44f3555d83c60322aadc12f09a95566390872d0da1555e09f87a2aaab039408b5305853e4c12aa9c6d1075555460bb826106d9553e5d1838f14b955360a18ae6aa970bdc4e455498b8216fc39a9531022e539c0718662aa8f14f45765543aa8627bc17a89d2aa8b14f44fc554385ee0be4595554181c60b72a9fc2ed173554f616b8662aa772f545d8838714d554e6a9c908908e63c12a9cc47908d63c22a9bc0a5018d545e2e185c10b7e1ca4a8b8355062e00740cf827705ae)) (q (ReplayFast.packedGroup 6 0x11cc23c91f10f9243ca870c44d04f2557cab485df0076093c3dc875f0f7e2034ac982c72372436612787b90ebe1efc40687b70f861d6c86c90fd240a4384214852f256143f62fe861d2bf643f486950d9a42a47ac86c84290bfe14ec98651b9ab2609e42ef82a32b9647148d99553237155a6ac9955f0cc20b1c13c85c10bbe55a433690fb1ebe1edc3e5864108d611fc7b687c91e3d55a62ef8f7b1ec2010c127844d0f7e1ee47b3880d0ebe554e2fe930d21fb14ec21450fb849e544c0218f5e9b1b36343db405584f217042ef955f058e198415382d700aa19b432085f721ee1edc3df87cb0eea11fc78f8e93089200ec07e807d00b243d287bc24f2a2600d4727447faa1622ac15a95a11ed90156aaf86612a2a09e416382a705ae09840d68255055a0dc42cd85df0c9a17dc23f882f049e1edc3df87cb0eea43ec03e805500b2112487b50fb9dba3b84aac86c72ad920be01a803b1ca111fe215957f084e557c3309515058e177c32680d72ab255b439d86ab105e1edc3e5847f21f61b1c87e482f849a093c34d803b1efd11fe1f7859b1156122c418882f10661f9c413871b069e11fc1d9930a80ab0154041551597920be44f84fa59f4a4bd406447d994d227ec5dd8bfd05fa087ca2b81670fb21fa43dc879d049e00d401f8188a06b559474ad03524b53a3674a82d71d19496eace8a549f4b496c5e989fb05da3e945cd48858c4e2e6c3308bdf01ae0a9c1308bbb17a608941f585df0c9a29a40b395150f96221432255158b3622ac15a809b25bd514e9f484b2a4b7557c7d2c6610e4203249d084b280ab22ac0b383ef13de27c403e82210012015415892df09160ec4a2988309a6f010c69b47efa4b6040a0f8c6050fdd06b65d982f913d503ae0d680eb03e208c47d2538fa7c629aa982d30520793eae90f8f7b08da48127cfcf9f065a3eaa966d5691671408609895e290df1f643dc824e83e303ac0d681f117a62cdc53484ad17f221bc577822b1f4921be3a282290af2169c4378801271e0f4ca9641f1835a07c417a8fd5895a2f4452e95590a7a55c20f8c1ad01d607c42568b3483e3569c0f88fa5ab8255220f8cb2b04521d0c1158ac30af2169c437880103e1398609784d283e32b0c59582290e8239840f884009cc32cac1c395528cef563459b41f187b6554a0dfd19f06564082075c1ad095a19dc0d685c10b7e03ac5fc95330e4208c420883e715de0f4c05a834d07c62f140c781bf0f42219410e85c129ba55cc2df95412c0e570c00885a704ea1cf41cd8bfc81d71c8433b81ad046210441e9877b03e20a4414980b505d60f9c1f180eb15b62e645c88741043a15e40c7939681d71704390823108220f8ca6e83e72ae616fc07595412c0e545405195c3002a013402581a90f2e39826decdbd1cd20cac75d4e618f3616142884d698a7a2bc23cdcbad14ae14e45d34797ac1a399a075c72104621044ab980450196570c052960701d519de3bd81f1051e06b433b811128b519de3bd81f1052209ec0d685c10e521ccc39086770f362f4c1738b9b0cc22f7c3cb8aef259a2ebcaba85810b162fd45f48d6908aa051c80a8fa51cc20cb494b83551fa955d60d682330e4216b2401c52f17dd1e6e33b877b03e20a440d685c105ea56343308bc90f2e2b8c966955329b616042c58bcf179635a422a81470222398233bc77b03e20a3c0d6879b17a62fe411487452a5a0f4c20087ff10d619da3cdc0b50b821ca417a958d17a219843a0952d07a61e5c571821d259a15e42d388650f4207040df94d103162f3c2b385852aa6051c5e5426b90a206520f8c1ad0ef62cdc39081f12ae612b45958743016a2cd4114826b15860d3433b886510de1e84400952d07a6070440183372aa509aeac680e30b8a16fc39a8733045602fc060826b2a5a072c1f282131cd64f22387c53d2b4d07c60d6877b0b8216fc390870f07f608c4208879b166a0f8ca6e81f1282b03cc2ef85bf058e550417d96070fb2570c3dc802f049d07c62538662838307040f881c28f3706b405a870f166e4bd45618721046210441e98741043a0f8c594818f069a4e5a3ccc03f049d1c3e1b88b37016a06b4595958d0e861c3ca9683d30f2e2b0c10d84010ffe21ac3d38677166a536caba87988f2f038c2e287968f3315aca0a8b2e8f2f08ac05f80c104d60e82387d553166d19de2d3834d8ad6536a135c7350e66495ca2682132792065c135802c835b1dec1a68677052209ec149828f0f8e1984a8e85c30e421cb44fd8bdf0b36035c387840d08264b245fc81fd045a29a45778baf027e06b45dd83e306d649547f4470f869a19dc148827b05260a3cb058aef175e54744fd87c70cc22f7c387859b14d21e5c5fe83a70a6a2fbca14844d2b0d1e5e09f83d307362eec0b387a307c62f12387c0d70b364bdc5fc8a69027e06b45dd839b2bad06b610c83ef02ce06243cb879b0f321f8c3b3878510ce0d4c081870f035a169aaa5c53b17d10d3633b951d0e421cb4b05834d08261b54aa555438ad64f1a1a6c2f704f627a4aa18291051e56a4a96834d13d60e6caa594270a6a27d429d93c7250e27cc27f85f6869b085c09f816703121e5c3f1834d06060f8c4f6560d86563adab05d2f52a39576629e8b388cef547439095d9081a104c964822d13a62cdc56180bb0ced5766aec8b36ac0b) (q (ReplayFast.packedGroup 6 0x6b411884110dfe17d4071866f176246f495b8cf30a7614f42888c3c8cdf038c0d687212ae60e9c118841107c60f9c2e085bf1f2a46f495b80b519e65374aa083552c0e4c2c6de818b0cde0a7c5c48ad90af204fc9474b838a662e0a7cac0e30e4206b411884112ae60e9c1f185c1237a4adc67994dd2a820d5498586151f294d4e02c9491282601f26decdbd2bd54c2ea758bcf030239fa7cac721035a08c420883e30b82537402a86ff07ce55cc1fd8b351586505409f85791f2946f639081ad2ae60e9c2269429260946e63968721035a55cc87ec6d1074d43ee197834320cd43de390872d0da70e7c3694fd593f20bc45cc4e3f8dfe4f1a387ce7f065a3ada2a5c13f163106b60d6870f0e421cb453486d117fa14f429a853b17f22fbc87d8be8835b1c8439681ad0a9638fc0d695a705ea58240d684ad2a393d9e2c585109c7f06b47ea951c8a971b44ab841ad8e421cb471f9595035a0be471f8f670e1e1cb4ac985350a7627d487d957e835b1c8439686d11c7e55b439d870f2b2627bcaaf86612a2a3d9c87b81ad0a9609541d282a4a1f722cc0fe95b6a1ef14d4ada8bcca1c3008c9e450d982e2134a7b3c7210e5a38fc7b394cd0da2564c7d2c53d2ad93d9eac987210e5a2f4429e95949c7f0244387c7210e5a1b443878e3f166e3e945fe83931ecd433684682911d913e963878bd29ecf0eaca2d470f9c7e547425687210e5a1b447b38e3f0e1d1dc60b395028ebb1dc43ae4f678e421cb43688e3f2a3a12b471f8f668e1f0bd4ab8870f16693e3e2b3856103424c727b3d5710e1e2f4279fc74526a52f3ea758f9690e753b47c7454b81ae1aac1f7859b0e52193410f816728ae1fa43f3883503f221cc245818b0a96114c5e78f218b02159a78dc2a704c23c6a71fce3f054e0984390872d0da23c6e1d282ac9dbb14f452e4e3f9c7e3a46aaf89fb173754fc5e946778cee56345e982e717353a3e52e8a5505de29a2746c5fd0ed538fe2e085bf2a6531ee2998c7a9c2b566ca3380ca9b6f55dc6ab4d3780ea05e2679c04b2b052ed639a87330e5a0dbc1e18212915717042df86630e4208c420883990e6a0a8cad5405580aa22ac53440ebabae2fe202ac7210e5a1b442e380eb00aa024415382ad176a0bbc4558cf307f60e92679c26114a932f629c853d17d52ed62e3805501d6024415688ab176a0e7c52e4bb58b8e015425688ab14ce29ac29b95d314c128b601a8e1491571c8439686d10b8e015425688ab17f614ecae98be6915714f429c95d317d5221629e8bd4905f04c410947d9870e0dec5cf477ba37a3d2c7a1846b1e8917ee13083a486133b7476884731c9d0ace5e882b185de2e6207cc035253a0164955405581d61dec7d2805513f603e4534806f0e420ac43308b9b05da03545e982b3081a4b241168aef01760f4c10f81030f021e841a69585175d0ace1cf82b2856329a410f806f0b8216fc390864d0e5a198c5ef82c701ae0c24226844f05620a9436c8bfd28b21fa43c388352b92040a158c0d700de09e42ef864d05460ac42fd81032a261ee43af8d570c3617fc23c90cc8bf71dfc416848b091a18946ab834fa95621f2184c2c714d209e42ef87210e5a11342278309049e43643df82a304c2203436c8bbb17fa0e0c29d842923650c26021803b1ec103e63bd80eb1f4a01544fd82ad01f219845cd82ed17a60e7c53482b397fa127cabc40f98bbe1dec07582791f4a01544fd82a704aa0ab41b885c10b7e198c5ef82d704c22eec07c82c70566544c07e87b70f721f2c3af950b1d26355c748844908f23a3a159c77b01d63e9402a85df055a0a9c12a85c10b7e198c1638261056609e44fd837117be0b5c5dd80f9110a38fc78f929d145a1eec2da94aa85670dc413c83fb073e1f6207cc0d7058e1934417824f0f6e1eec3dc87cb0fb61d7c17e80f901fa3b74746861b012e16d415a40f987de166c7908f7b1156186c310848b0b6a17ec39f883110660acc3f3871b07660d3a07bc17706d9015639080550b7e1cb407b866101f2022418482a5082609dc22686d92b2d11fea1489f4861319841cf9565093e3a5207cc48504f2170c2ef85bf055a0a9c1cc956104ee004400e8441062e114421580f902be206c91a8db681f310ac0af8dbd29d635b4a7640f780aa09e42e085bf0cc60b1c07b80f90cda0ac415195fe8563177c15895130f6e1f0c226844f08f243440f891e88563177c78c844d089e3d9487d830903e103e607b85c10b7e198c02a95ff058e0fec13c85df054603e401d824f0f761f6c17d844d089e436405d80ffa5ea28ca07cc5df1ef63c6c226844f1ece3d8469b95fa81ef17042df8663058e01541fd82790bbe0ab4153837107320e7c16b80f70cda43dc3db87bb0f961f6c8708f1f0c4e11fa07bc5c10b7e198c16382db04aa0fec2e185df0e521ccc390864d0e5a20bc12787b70f761f2c3ed82fb09664bdc11a95572b4603e407b80fd01fe32f46608e8d1d724c2c45583b11da611940578bb5255d03e616b8255058e1ca439987210c9a1cb467b8e5119e63c8479f80f9020222ac7b78465012a02bc15892af07622ed60b292df03f2297c5da87e928ad438616382d705f6542c07e8e9280ab0154390872d2b264384215957f0da214ecab650e1aabe198416382790bbe55a401d824f0f6e1f2c870866d2a16) (ReplayFast.packedGroup 6 0x1314224850c876b1aac0b383ef0b361cec394864d01ae087ca708831106e20cc3f387ab0e36540c0c583b506022f0c1f183cc8a93554402a830529561cb43eb87210cc2553c2a4823101c6024420892b7089233ccaa684c50a1915262ca873b0c9a1cb4aa684c50a4a0594102853d14be29644d983ef0d56089c06b94e129fe20dc419856b0f561c6c264854914c9554602a94ab0e5a10ccaa893ad284e2f9aaa8c4332a9f0154a55872d275a5536a138cbd14c152ae32e865f2a2e52aca99554991a6235c2ee5533929e25442ee5517928a25242ee54aba37a4c24a09c53d11a546f629e88d68faf0e64aa847cf839a032a182c65b0fae5474256865b0e421cb41828a6917f214f41b5c6d117f90c163eb87210e5a569c18287cf05ea2f4429e836a8f9f1c843968b3529da0e8436a43058fae569c182865b2a3a54fc02a87cf05ea24c45e89309265a14cc5e647cf860a0154a09932d279d0c1632d87cf237a1f5cad382f5060a2f42545ca8b277d1f5e3eb84ad29561f5c3908231082255cc396953314ce1b4402a80e3074e29aca8b93e2aa671c8439686d12a6554fe12282432a8154ce3908231082255cc02a80e3074e4c14a8bc7350e6605dca1492870426108426295b104864c22a76d5d9148152aea5584ad0fad53ae5e78a5714c2051c51947cf8f9e29a2a55d55928b34efca138a6b0a722feaa13c53b0a6e299a9dfca61197a2f9a8deca41166a436629c8b2e8faf436411a88b32ab2196c3eb91bd0a763ba286cc7210e5a1b4432d93bf21b1506645e88bb0bb9504e48a891926114efe32d91bd0a7a3ba29d6c4c50a414d262ee932d898a4a1a8ded5a914d14366ade8bf89dd3509c5fe47d78fae2fa2745c9fd05da2e72075c0eb13f135a69a48b34972b115496f4abb87ca1c0a4a3c52721b214824a1c0a905811f8e0ca93f1277d123609f8d6888b30a4c13d8e8a88af553c1ca838914ad02761e68bc280ab02742578054869b0a7c14282912065027604e84ab00a9027604e87210e5a26cc4fc853d0da227f20bec141038102760be809d00aa196c390872d069a0bb41b5c6d117a90d36390872d0da22e72182c539179505f604e80550cb603ac29e813c828b16249d6413d94aa0bb452e40eb97a20bb45cc409d80aa03ac87b809d13fa26cc255954481ff0dc4156409d95760154075809d01fe12ac53340ff81fe43dc535873d044e196452f8a5711aa234406a82790e42193405d85790b4e53fc431886510d220b43d0878527c2040c22c806f027a0f4c1ec840d14b6545c153413d80b2070c09e81450eb21dbc43d409da5ea03ac55d80c900aa027487b8af10a7a12ac576409d80aa05f404e84ab17590276390872d013a12ac3698bfa813b04fc10f80d50cb2170c1c780bb09562f7432483051772059c04e94190205027605d821f01aa01cc038809c860b1c843968399081a4b2477483e303fa49541b5409d869a250c4a3813f0bbe1ca4390864d013a1e7ca55418d87a61c0a04ec6ab02ce166c1c783f10fc620b43b3945706a24f84246809d031a18141828457265905f6390872d02fa14f43698bb082fb04fc29e90f7043e035402a86590e522f8405d857902fa040c3bf8781105a1e849f093bf0376114c5fb818b197a16142b3417d82fa061c02a86490b2a1ca4390870307a60f8c3d18bc6957703ac02a865b14aa196c2558b990a7a43dc5ce40eb80aa196c07589ed93da2aec4f782e713cd2aee4e989ed95760bcc1748b9288ff05dc1b740eba5ea015432d90fd28b246f4a0984ab2692196439487210c9a03ac09f8b9513e2279c06e83f10af211fc38149eb85223e5a23fc2230b2a0f4c1f189ed031e533c3cf882d0ece12340b38169086611fc4f54b9580aa196c8de90fd01d604fc11186590e521c841748077172a035c2bc80bb02061e043d094ab8e060f4c0e15459a826290402a865b0bee556421581ad0a762cbaa0ac53d1361504e33c8054a69327e41748b98a37b26cc1748a54a1fb27a459282e9171906b659c89fd05d22e72075c9c905d22b6a02ac0eb14d21c840d680eb00aa17d48de8231082212b497a83e30dfe0f4c87e51bd835a03ac02a89b305e229543308c83096546e6acd93c8a1fb299c52b8a3314b61d0410e8579031e169c43287a1299e4bec09c851114c1387687e8e1d15fd43f609f8141187d38760a18b16990738fc97b4bcf979e553456e4bcf827e05045d348ab8a6a2772075c1ad01d64bdc71f805485ff2fec1c18bb881d70bfc0d688ab0f8e43dc07548ab8cc20bfc25947dd87de3872337d3490b4d03ae07595650a7a3f5217fc4ad0cde06b417f8c470fba46e487b95da8fbb1c84ab9839b2bca2ec217fc66f0e4206b411884112ae603cc1fd80550bea170c2ef8bcf04f20e6404882a72a9222ac16d8cf3058e568c37f82ff0fba220c7ca86210a2246f25e7c1ad0e4255cc39690fd0b8216fca9980e300aa1c840d6823108221bfc1f183e72ae60e6c33785f50b82320caa48cf329ba1444aa083551b7a2f3c5c5853b16f1320e39a8733011a204428895e719052f3e14f8291179d19be39081ad04621044ab980550bea19bc87b8091054e552445582db19e61bfc288930ba37a2fec29c8beaa37b14ec29e8be68cdf1c8439686d10cdd3e56a758bcf979e43ec855466f8b8216fca9980550e42))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc3908d68a61718cc2324c8f991e319c1778c1ea60b321c1778c60a5f7028c0508212a57b013406150f782620eec18947cf81461f3a81ec635058140d6181941e9d17045c07186769ad34c9413b4cdf838a032a65ec53111c92ef629e8bbc97e305941b74bbd8a76316a5cdc05f02f129162c593c692bf4bd446649518a622ad246fc8df0706257a4a4c2450486091ca1c40eb895603aa46bc37517650156aac80548f470e1c5d741b984360f6c200409d9bda164a02ac05503721e8c5344055813a01540dc84ab17f91e762e585d10cc5027602a879d095606e404e8b9b10a712b44fd41958b36065436f885290ef2e9422a8baa8fdb2f5c22a8be48fbb2f2c5cb82ed13e51e7602a8721046a29143ce47a3895601523cec055095606e4aa5465d88e24f82246c48d15ba0f5c5d0448d87b60f5457041ad83460b0202ac1ad037229a42578054835b06b402a81b9095e2ff20d6c0550a7a06e42578bf880ab027402a82ff035a04f609e89b285ff3a2c5ea41ad8a7a03aa02ac1b9013a0154390945905fe06b45fe894f12a227f45358bfb0caa1974964822d0f3a2ec45de8a6b06ea12323ced32d17e119761b8839925ea12365358bbd02ce2ec45fd8595091a2bc43698bc707c61c8420881fb03fa1972369c3d90f45197653587290e5a0f3495c852526090bfea2c809d05fe27e45338d690da61c8496481fd03722fe402a89451292195439685350cba2fb2369d2f507322ee45338167175a0dc40dc8bf90cb22f742cd8055128a252432a8aed027e1b4c1e987a307c62f0a369ca670e421cb420881fd260a1976262852485ff4bd4a2c853d05fd132e0fd841085ff1cf42ca81b9013a015453489b314aa234c46b8a330cb2089c06a865514be4f8c26282ff10c615e42d342ff87e21934396882d277a0bfc219876702ca14a20dcc09d037256ec26584ad0cba027426581b90e421fb4118841107a6193439688770da6299c52c8a6b14ae16543a086ab07c6296c3ee8a650b0a14c453184c3287a08140b1465d8cba027426581b90fda1e7243bc09d037257323f6d4692b991e76533954d14d50ace0c783d925f506e6aac84cb013a06e4adc853d095a0aca0dcc1b90cbb12b426541b9a5ea4c2c39084cb046210441e9865d0cca01540dc8bfb15e22ef45d8813f07c62f1c65e818f0ad61614a678bf70f3e1fb495f41b98e42132c118841107a655cc1b8865d013a14f45cc8aed17722eb410b8167027e0f8c5e1818f0606540c3f487a70f3a337c0dc818917ba02d403795548cbb1c8443b84cb0cba08cc522465d813a1974adc853d05653e9604882aa90634acc943465d813a1c8426586d30cba14f44184cbd8e36536a43bc09d197a56e429d87d690a7214c43b4cbd8996027439086d3197a20c62568b3505d62e62400c03525564a723ebcb9705de2f2a3b6cba305de2e3238dc62b0c951b4e1cc95728cbb2e741758b388997199404e955f0f8e43dc32e84cb013a1c84aaf82351489197604e90348997027433287c72abe56fc265865d060a14e47ea465d813a132cadf853b2ac9132e5cb82f113e50dae2568bf8813b196c04e8055099629a432d87210e5a0dac32d865d17f2252c4a693092b161cb4262852503fa22ca32ed5590cb6575a265c65b013a2fa4aac865b013a29a432d809d0a762ff204ed5590139122600c802701950c1611a945e813b027425684cb2b26132cab680550cbe19747d286612a2a0274182853b0a6a55fc39092bd2ada1cec326872d08ae560436989ef13ea272411093ad098a0f6c2198525080207f43ff85ad106a15fc24446d385f22f3499693ad074a113415644cb813a0c1433083b5082608d497b93c706e2555c39d84cb14be296452b859b0d561c6c51989b32aba22cc52b8a612b3e1a6c369471ba5ee0f4c390864d0eda160c52d87dd14c91b4e0a380bb1df1132e04e92f7046a0c141da841306e2555c29d84cb116627ca265c09d25ee08d418283b508260dc4aab853b0cc2132c4598bd6899702741828235076a166c459853b25ee104c1b884cb02ce0f4c97a83e315ce2f3c3d18bc089135384244845513ed132e29d8bb685ff1ca432681f5031606442458a6508a6132c2b4409d8e421cb436887d714ce4c143eb8bfb0e5a015432f865d060a545c17f8bd1299a1b4c5dc86ab02ce0e54110809101c61d0c1f5866117ba166c394864d0a762f9c9d684c50866149410281fd022e549c2b48bf308aa1224418883710661f9c400871b06a2100436f830107a60272369c2610da51f5eaac87d7271e1f5c3a082ff060a197432f866100aa564c07195490e521934396809114be297453582292a9a4eb426284330a4a08140fe81172a4e15a4532856d08aa169ca1684889f4b506417c892f126217723ebd5590fad33ce21284210a411f5e17f83050fae3e94453c09105591f5e17f83a5260a0c14130865d0cbe015439686d382ee0dbc9438549848e109434985dc85ff1c84182872d0da60bfc2a4930514cd152617f903d05fe14f49f143b58732505c13088a685ff0c1487b82ff0e5a0c143eb872100aa52ac5358bfb197a4eb4262852503fa0834964841106e2555c04892b7089233cc28642ff8d86015418294ab0e5a1f5c39086612aa215245338bdd17720bfc1da89f90462038c0488411256e33cca138be7275a) (ReplayFast.packedGroup 6 0x1b8e3718700abcb5214016935500c20b8a863c27b051e431a172c24305c9578e62582e48ca70894a924403844a100a1ffc65327c20ffc16955d9a74e041a941c03f04a24a0c0a45581ab022ebaae5c9f317960be45f455c197962e9c1ea8bc0ab7f560c89b916109fa3f12acdd11f2b364112adec9e9175e0bdc59255bb8c6e1182adcc5910e1156d6752846f1d4156ae394871d0cf942760bb9429250e568484e53b18e3a1c9c36843ff906a1f520a9c74327620ffa0a6c15300060532ad4c2912b4536de02c866d0bc20a7c6db4e2583fe499a0dbc741043a38920d9c1b3036e3eeaad3c4fd0d5954f689c8f3308da453aa84c0332a1135de2f48d76861f04b418746358c6a54f2ad2c6792ac9554e2f99552a197077c86549cd843e2732790c6e51e411dc61c18770a75b1adc9d653bd8ca64ef2644c0371911526e01a949aab4717b4a8941458dca051207bc6bf01ed568630795f0aa4f18cca93544387ca510a96fc59b25bd20fe08e883e8387552c0e1559da17609f4829559b850242ca867c6610846433c9854cbd8aa622d24cec6cb0d9a45924cbc51d09a923ae475899d11e523ae65e88eb0a6a265a65ec53d19792f8e5308be70a662f8a9acd35909e213cc7e54a638a5614e453155878bba5524a8b8533127548ce3198460a19f00949844b7f97122dfc29a8a4e800b17bc002501ba466433c27984db20352abe5578c80a0ff561c83f559597fe1a9263ec5750af231f2ac6c4e91eb541fe91484e720453c0e83f8f02ab0f139427e958705024062ac3c4e509fa3e4aac2cf3305023c529c5d38b2259001600286a2ab07560c7e584f71f79560e27d84f922794e2e823828121692afe1c98abe9d13038c08b4c7b8c1209c2557cc7b155e2ad62958ab498f714e463d4a998ce62a6463346738e824e2c339434d869a3a225c1cb8314a614c45254b838a7a2e0a44ac8952a9d55fe2978b7eaa7b1824a9e523d8bce016491e557b965629041ca8b38aaf3518cabbcea905324152abacb2b16b22cd2ab8c607092a198aaa6d54d17a1549644a93a896072c0c38d53898d8e549244ac895271155b626f84ef244d405e27a84ed09ba405aab4cbcb15ce0f5c5e0507fa0fa11b483f535da6ba36a2ab3cf0f04fe3c62ab2c5f50e35558671e82811c9d1166787828d1df50d361a684592bdd247e91990cf09b6428a48ec8cf123a14cc48f4fe79fc63fac2728fe69d0b0a5474252ff823a139c97f555f806a01ec9548252aaaf17c48b355558bce48c2aa9c5eb0bca42a2aa8c5e70bda17cc9024ed785021daa762cec509fa139c8df4ec5a36a13a48d64e639d8a397c73184e51cd13b1676284fd09ce3b5a762cecd09d23b12a0bc58529554d6689e84f51f79432e025850126e53a268658ea71d1239b2865d0cb26b2409a865c29904fe42ea816cea7052e39b264ed04b193a41223e2c0150f893a2614c82811d0939ce8168ec11ce60a04744502da196420c146902ca19709fc14c90caa5570b5c81e523d806a4aac128522ba456482426e91faa457136c278922a977b010427e92d096131a4c91e4a3b87da06524c0ca3b1301237eafa8bbd11bd2606a0b8b0886fb0df44c0497592ce26244868975133e1aac2ba8194aa9f1d0c2024a9998c214d454e48df95322a721bec37d072a237a9c4c7430ce519c69c48670953314dc54c5403842e500aaa6caed07ae2f0a0d6d345035a4c7aaa5c421083e114251dd4170442086c51d5397826a14328f9c4250032107c0158c2982b214224c0c98111e922d6319849108c11f962c287008e33089c38c4133985204cc45a847b08ee47ca38cc0bb0af24e5a369c05b04bd0ede09f816707060c0c0c786d30ee21c641db87e4aa2b162c3825503887e14a2a7fc1fd082106e609f81b8a99f0ab41ad82a6a99b36f47ca935310e550661cc840c982f0bc460a46e98dd2305c62e49cd8442085c4e64c1785da305a501ca1514420bbc501536f8e6a1ccca0c936f04ed50b6a1685a68fdf1fbc2d354399a3e4a9a991c43f285148f609a84d29417160438048c99192559c50d838f137523265d88a0b072a26da45fc8c905de22fa6bacd75247a31a41768c20a47b48f49914d75a87228ba688cd7500fd26d6a668d1113760bbc4da54cd953e270c1768a78a95713542865439a47a286a60dcc19183e14cc60d4c198a7a14d460c54278256141a982c017004a0312647c44100d90db696481fd06d92e562cd8b9486fb237c1be88da930326041bd896c905f1cd4399812d105d322ead291c4986b1d0c2004c2d8e7e10024a8d601185a254455e4c2d8a7a14d46434ab1986a2ac4616895126092ac661a8c8f19162ac261acc35185a4c142988a9b05de29d2616c53d0a6a30b261acc8f156214cc61a4c518c0e111a619c46d20092c668568b0b9f320cbc8344aff95fe30cc62883d91615152e2a58b189fbb0cb47ee52ad806a4ab2a0cc0671ad1505e114821d044628da560c1fd2af52ac65588ac0960716fc58153ff803e006c008826724ae01b29c7cd69054d4cb6193916aa2d3469c7f0832f22d12ac655082ef14f5152e2a5814715614c1655e8a9d05de29da584ca9d042e2c2261acc1b05de3192616d3051831070e61a860708a106e61ed81b927fe070a581c5c10cc52bfe5818aff07ae30b2581c3db07aa2c0a6b4c7350e52)) (q (ReplayFast.packedGroup 6 0x92c26b805920ca06042f484be8b7711248c4414bacde442205bc181023a107401c80590a2a59dc2dd85b7087a206c3ca8777001e052c05b807aacef060408e803900b2145425e9677108159ee20e80590a2a003c42084bcab2b113c75a44bf86862294aaf87bf01761e4c0a6424b88e611ecaca84bf002a046401184310b82092c0c0967b2cfa13d4681c3431a0559f68c99505233959ee832950520c1092e25f95950892046401c81812cf6137c125567b827228b4b3d9066897f59f425f959502721124516919720ce060408e967b9f2a340a516c039030228b482f906300b21454a48811d103659de3ca8777029602ec03d44bfacee12fcaca8473263a59e4289967aacef12fcaca847b2cfe465498e85132ced59feb3b85152c9b11248c5467fa63a144c33f96792c9a419233fc67f20c159f625f9595007211cc23d818109be092c98e85132cee59e4b3dd0610892464433fc67f230d59de8328449233659368c5867fac3a5242125d0630892465c8c4929d0532092c3df44bfab2a11cc23d85d10b8610c400984bf09ea137c224919308ce19fc8cd8553232d19fe2e8846508ce121433f8553233919fe83191892c3a35b225fc5c30862004c2e8867f2b2a11cc23d96770892466c8c8918d2a0a11942338059232e12142a2811d0a2a593425f5677ab2a06042e184310026174433f847308f628b4832906108ce11242a2905f2cee54148315677823a12fc3f5966c945b178401c929d05321efc51687930eea02ec03f800b0295565609c9677089e3adc73785ed1b7a3aec94a86c72b2959de2279676acf3154c269567789ea3aeaafec32d067e0d0c7e74fdf9fbe0cac19e91769fbf3fec1928fdeaa530984171478b82ce1e2c3b85525843202ec9e854ad86f60bbc44a40f9853203e2a00c2c92a1534b61fa83f31a594f962d093e486371a3418d53c389ae0574adf42b38af60aca871c2f92a4942ce28895050a1907ce0bb86bf251a0dbc13083aa8217438c87f83af2225041608281f302153f9e27784ed1f953b1606b94868aa3169ca0085509d331d542064e85865e415a730c3e3082119c633893569bd303bc3478e609bcb0bdc12b80d50ca222c49e1810884fb09f413f8e989bb73a148594dd787361ad436c4dc39d8a3f9a6d1c62f08cd34de69b82129b0f583c8c2832b200d35c62f985e723611de601d82530ef202f2689c3932bf90b9612282e499b74a1c9294b8f8e9e0e7436c46558caa19f22dec3f707f22e341818b8e831b16f46f2818d2952336c1fa8c4b08e6375a0c6c5bd1b0e0fd41fb83f91ae22e445c7818d171a50ac1818da2831b06346e183f707f22e3c1fa8b911a26376c6d183031719376e39583f50e4a0fdc1fc83f3295a376c6f483e909d21c042c88b96831b1cac392818c9a7f54a439b45bd9b0e529c6b883f91a7e37a42de8d1306862e322dec3f507ee0fe45c6942b0b7935c602482c91ae159d603a9673808e057ab38c221044a27020d9c1b31dca06d4793566f81fa36dab36c515292159ae052952a997f012c65f5669823a13a434284beaccf025c2d8d6670b6216bc12ec25d0569599e1278d8d0f6e16d43e582b4a7af179c14c929d27ae34f26c6cd8d049d4c4e3aa867c8337510c0cd931303d2012ca0256658d66148232fc3f90cbe1ce20d2c58102c506860d281a0ac5b0114b1656638d6659863a986d8acbf1d6c21b565d834e1bc41e641b9870e06e2b2dc4f51a4d5966027843083430684016564189da5902b2bc4f109da13746ef85531bb94f5600993d4acab011c9b95653840e15a2b28c6e50ad1593e2f884e1067e35cab26c7eb08714dee2f7937aac9702bc2335649802e00a40ad564789da377ab22d4b51955589ea5a96271b6558a6b14962eac8713d464b564189ea348ab1fc59b0b2e027c314845aac7b1724325563b8e9e57d2b1cc7512be936ce2cc85951b6537169778dc4ac6f06ac064549b8686526ab1ac1df276958ce405884b0a814cc62809330ac63140412c537b89ca10a49bd962f8b2e166434284b8ac5b029c016562ba6f612e2b14c839108d589e42588168a8306042a054b58b361664a5a5625909615029b6c29726d94e662cb8599023a12ea15bc0590871064e02581df2731026e3e5809b056e064c3ac56238d9a1882b10c74d08191ece2f987b2ac3f1edc94e561d9036586e3e0929cac3317a432243ff81ba0ffa79fc2291e7d585e1fb86b50e715856353872d06a609541714d9d81623672b09c017004a031a91fd23f04ed583eb078343065a3f42b08c9e901762b72a1bd2f7046a1bfc2d643c1878250dab07cf8d065e4172437c65b24ce21bc16f560d8d1a0c52611c5f1184545368af914d08e63cc2347c68f0d161ce2b03cda90f925806073927c90df039c16142fd90de0bf2affc6e707a157ee35886af0bb94e9e11293a6a13b1afc84e55f58d661b42af8c22500ee0bcc9d3d3a7021157be17c954eabd71d4cab9559d88be1272acdc7470e0154a605a81e4a12b3b8c1978efea073425481c4b69845654a437f81e69687079c05a823c81071acc29340818106000404048918bde22443438f5c93ab27545a189e305da2da2501d16109d644f2374c6e914052cf6acd959d052e0a2c81341538c9e054a4ecc60b0e7127564ec82f905de27524eccb3d05e22762af3c7510b59) (q (ReplayFast.packedGroup 6 0xbdc50648ab915626c250ac2f514293f4698485dd0c6249f2528c5371fa128f670e8a3d028e2a1a4e1c9c314a140be37985109fb718ac31893a29fb3293c5c4853b16ed3f46524853d16f53acea10930b1d653ad61e084090e713ace3e482de9d631acc5f74c878a72321a757c33709e61eb24e1c9c305e62a7a72cc9b1148e0be45284dd7898e05c425d4d75aaa2554c9704c5d8ea6375a4dad58b14d11ba66ba89b50a761ba25bccbd52ad62ff2510ca2118ba2de26d3cda71fda13c47fd4da789e613d48e74c5d85e631725b0c2f705f22d825c1cad515b214f45184b7f97062dfa6d2cb4505e227926d0c4110e3a0f3a6c3c6b30d7e0e9a6a3c74d1a8d343e8d684dd2369342e80384ed2001336e27984f12049182e30586b3088d0026164862729de002415a4cbd89760e9a64cc12b2ce5321636390d498c7154c28647d18c621f42606cc0d205e0a1c8464c0d852609ec8684b8197020a4c13d90dc9703426c1439030940f0a1c78748ad8842110c9a442e7915a0b9c5034b1b83fe0b8a173c2e905ce2862503ca0705e63032515d5df14552786a0a89e0952b289c815828720ed289e14990c6932f5404065483f89be20fa444c2c9075e2e423e8d301057e02a417147ad8be632623bec6b30db119fe3a393b10e05150e07182e289771acc292447f843a15bc2d344378c62537220ec74926d50d3e02a867c83171afc23f413ba2220cac7e540f59b0e424205ec553161101f60c5888901ea11e482e9103017a09e4ad187bf0eea17b407a847902763ab4018847322f603f403e805922f252e48c090ed0cda189c32242598bc219b4b11418b88f203d405e8279031504ee05e827908f203d42269179230217f409d888303171f04ad1905c8277178413c861b0cda440a05ec34f08f203d40c68da508e645ec8c0841d1d5a11348bc85fd017a45f428a818b0efa02ac33f843d086e002c24284610a8a04ec42084bb09ae137cb3a8fd0827703d423c841d1d5a11348bc91810bfa02f48be85150cfe10dc09d87d10f82150c12c467f81ea11e433f477d81ea11e420e8ead089a45e48c085fd017a45f428a847322f6062c2328485086e19fe881881b0f8203d423c91810a874d8c82e418b81ea11e420e8ead230211cc8bd85c90c7643b409d90c3275e0b1ca8587cb0f6e41749b19102827711e407a867f230102f623c80f523021074756844d22f217f420c834f1b4206346d2847b22fe11cc8bd85531b3a048c876812f047e025c8c286c7132e062c10280af29be118c2e884852662134c26a8fd109ae144ca148039086e49ec40d881721861f443be884b0f5a016ca85853f0a86003c166813b287e02f24cbc0f508f211cc8bd847b22fe36940c6834f0aa610747569335132e119c23080130946024a4cbc47901ea06341a7841d1d5a3694239917b08f645fc2a98123025e11348c085c90ba21354a149327218619fe3d69102883b0d3c23c80f5031a369423d917f08e645ec037841d22fa154c091812f08a2123c2318461015e17444cb8212883b03d423c9185083a12d423c80f523021784239917b0d0a19fc8bc94b9091e43b43638a27218617fc1468a9524f1289e66d93108cff11e407a867f230102de26f80b6869f03d423c910303fe11cc8bd91810bc219b43d690c3069e12bc25087c9270a289c58d844d26225324756928d01fa0e748c286c713f9289e9ad95a104e611442e48cbd08c90d3e07a8479220646043d690c30cda178423d917f08e645ec5138279163652e4876834f0c421b1c8c2434f8c4e0d3a58dc279230245e46ab888320ba1f049b147ad81ea11e433685e108f645fc239917b050e17fc30d88790f961d6ca0090ed016252e43d69178944f440c0fe935b190a113408a91791a16154c8be85230a2a289c5c080bb05e62c6c1168c629a1716ec65ec013012532168c091031d5a11449ba80fd053e52e424793112b42278c9438cbd274528b62a984d48f5b4ac490e8515090a352c8be467f8aae440a2ddc46702d6369a2abc0312cdd0966239847901ea45ec24283ff0f92542c876424b8c6e155c233416b9b3a4e0c231414bac4a205a091c0ab0926118a07dc5572b7503d61258473089e03d48c88eb12326418436393d681eb113c125814b04b23f6c72c80f51fae59b4b0e8f8681eb092c02c8031029611ec7ec8d0f1a16106425a85531b3a3e1c7d7823b012e189c07c961f2c3a1d6407d80f5013652440b581230f590966227824b086611cc23d804f04b2467475a919b0bd21e548ca8503025610c42e1867e84b3092c9bc85050bbe17042e182590b76465c8339677234200ec02c851509ba1a1451687b71142567c8b94a2d8eb620e421c84b9090a151423045bb889e092c2dd879520d63aecb0e966c8f2b14542fe86c709ba1a14a07800b087a321440b45bba0c63acc9eb86c72331092e0a5847308f616ec22784491d5e3f4c8c5918726f214142e1918f20be1b1c14c929d0f7a1ee4445875f24da137412c91888297052c12585bb88924632125c47b0496052c2dd84b509ae113c2248a2d1d5d16ee2dd84ff2c99052e12584d700721e5427f95952cfa59fc227814b1d6559fe08e940f8d0a17a428a86c7097a20e4a07567da32e02dcb3bc44f1d6d5656125879509fe135c8cc80b72213113c75d479588f6467423d959508f6) (ReplayFast.packedGroup 6 0x4752399c1ab04050df63b8856b0842108c2128cf519e6148c8c386a70e3e1c9c3968165040a07f41068569093a0df43fa83510fd2236c4d0898b11e224443c589a908aa1cca478d18711ea23c43c589a891e314e42c8917a91b71dc4210842519ea33cc291820d08461cb424e82050e4e15a42eb802b11e214f447488e1062e236c46c48f18ee21e2c6798421084a33d4291820d08461cb424e82050e4e15a44cf89890bae00ac211831712ba236e22a919322de0cfc830478b8b161e2a3fac421084a461c67a88db12da14ec29e89650b16259a1bec37106f91cce43587f50e651e2e21084250a4608342118cf30e5a127410287270ad205948c38cf50f16232c47488db11ea23841f7853711da12ac9f484ad11e2233445c864f0322115410c80d725bd232e21084250a4608342118cf30e5a127410287270ad2461c01580190a7614e44d0898b13524fa4256815b1222232c0a080bb08aa3bc23c5c421084a148c102842319e61c9c2b4820d230e33d44b2899511c6263c1f7917b0b2e26449f484ad120e231410b819112a61e2a3b8c56b083e1084211842507a62aac4ad895f19ea33cc29191870e4e08147bc85690a1a25944ca88e3131e1dc48bd87e913221e9c9f48907032250d24afcaab1fae26344ad895f08421094471917b13224fa42568907118a04fc05d8ef30a2a3bba0dec21b032206f2831d1931e8211b48c2505f88421094831851520bd3f5e7bc933c9fa710842128fd70a2a3f4a7efc6b50db1256e4ad8f7983c22cf24adcaab12b53d6629a89949557135c015841f00321094555901a8417082c39c495ba67a256a350d2730d41389635a8368971f078c952437d881e0df259ec02b003205624afc02b00322aaa4a6c03b2ccd25063a9840c92731ad45c7490f865a4b4247fc5f3049d1b4e30286d291f31c9c381428385062cf2437c56d0fc51cce454870d08fd080e00c802b02b24cf2010c203004200ac01385d3083e0064212893127e60f8c16193a30e6646542c2816100aa4cdc49c4733a7e60f8c01385d305864e8c39980e327921d34ab9823107f200ac2e681a9042657141518489256d176e2c0919484074bd44984021a31624c443782030bb62534010858f096522f6afe8fde80430d1401085cd117a09d44a088f8917b22f41cf8911119a14f429d890d0b16241a45ec8bd129a243c47f856b082624349ab88670fce104c486895f28be244429e88cc92bf104c48681ff119a059c1ba853d2c2a5984488494d868a196c255894d25ea243447c88cd0a7a24441cf94830dfe3a624a6c0210b9a09e413a8941a65e0d3248cc73b1231176e10185db126124d60ff8e249233035c32782f70c2a4e02480c35d04e9176e4af88bd0bb62464997893512820e6c4804941803200ac93c88ff02b223e403b838b1cb639c41a18ebe926b4bd448845db884210944808cf525ea176a480d2f5120124661da890112da08b4a2f45db8a6a242a108c59b11c1080e498886f117a3d640d582030422462c2eb85c50ba61734a8b85db073e54cc29e95488bb717342e985c50bae545c4a682190ad6246417b85da88b3116414c9566842306ac1018f590421176e2eb85c50ba6173449a894d2a92246406b936926ad08463a685d70b8a174c2e68423084a4b2420681fb07a61bdc2b4894d1282545caa489290e82064409f866e8407009c2e982032a223a640ff83e305864e12101c74d0bae00ac01385d304060ed418b84cb24f5080e3a680270ba6108c212820308220f8c37b82c30422594c9c242038cb60fe40ff82031ef2499c39c835d0bb53d660d588bd2316009c00c80c50b16160420f8423084a24d44a08f59127149ee161938503fe104437f936a90df24c497a886e935b49ec4d48741135949ee39d873d134949e611683e7081521be49880270032031443751998e3a10428cbc533119945f68859161065a41427bcc0270ba61ca43738e25858649f2437d17d232e17142e991950c961d3401085cd1ef208441f184cb1d324f6c6a78e24842300ac01080270ba6173443782c3035209d49c281ff04220834964835d255d3de601385d30dce1bd41618f7927b5465e20f842302660ed42eb802b0b8a009c2e9864b062e132c161886f270a07fca8882a32a953de60ff938490530c0c3c544cb8e9a0f8c265931e904b4b3c9f888a889172094414882d10d23de42455195884610946d74f5988aa02ec7b484db1eb1464605d925ca3171984210842301de12728c4c20503fa07a28c3c6b319e545fe21084230c9a193c24e8984a2fb107c211813292a7108421180d501ae254a8bdc53d0a6645ec4ca86b3131945ee2998cf313191c2e077870a92a726143858952a2f316fc2e58654a11f54e484742f395c60bcc4e45173a12246d419b9006a10b3fe4842834323c943b6876833f1fbd43b68768f9b06523e1a876c327068241aa2adc7390ab6383286ec6f90de61ce2863c231259538b62478da89c1b1a3c269466f843a15bc3374b819c5a11e46774b138ada15e42bb8b12952b11e42368e0c8db31d4436c4a27944e3c2401e9088944f00ec0218f588507289c1418a94940f30345c0846d218e09ec50350c79e320a4c77d40f5ac1e03d2818c62b0c5a1ce2730c2e305be07fc73087d096372c6c2084ca58be6329272cce5905ee0bd44dd49b1969e)))) (q (q (ReplayFast.packedGroup 6 0x5b61228243124a0b74a4281ff0e4216b42c5892504860914a42872105ba07fc2d685810bb200a4269816d127d09062e385d50c9505b62cb80170b8e10c4492953f0486508412292b5290a1c8439482dd040e07fc2ec90cf048e0f4448885ad0ad64c143968949041a033c32685cf0a4a4b6c36f8241096e16c422a8961118225c448183ef02da08640c79281140116c61218245144e452c7b490f9212e436c905809704f6016c2d84241a60a24144618963130602ec10c816d04811b7e4b989091336261c36f84551049244639093a0921b046c579490ba3be42041969170920f1b9438248f58af24d2a420c2430829062610f807703110f261e481fb23320f2a0d3c1a7108123b611988b291d3175c36b88e58d6a0e82471c661261523860ef88d9814e4ed2466c5ff0bce0a0430e48cb8be6179482948c79fce3f12462c6b10c2122e69239130911f0cb4611485589e213748fb44d989da13ac26c91fc836706cc9a84841848e091437883d08fdf08742bc80bb0fdd0b9e17389d490673cb489a847922a11fd65108b61142a276a3b8c743111d1d8672c89c28ebb089c9e845db8aee2d622ebc74f0da1174e99b8fa3181a0a1c83f45cd84fa376a2e2c7290e0915a61f196208a1f46ac7a345098e4e1c12244d2231ee247d42398f62832b0fb439d819488ff1d7403f44258ca249da211c395044257ba0cac64f032910869388d3c883f164428740db8e9a55ca015c71901760ccc94740279f063ebc1968fb480430e2c1cb8bb080331094010841f01b6009c7ab80190a11009e06d8027230e176a00cc425004200ac20f80190a0e057a06dc421084a009c29181fd004233cc38f85ad230e107c47689a90a76141c06d42038c9e438a013c027040626649f480210056107c00c84251852009c101890b0ba617342e285d711ca0084015841f003210944c6815b02820df691b900109b23ffa101c02100560064101842323e63d440ad93c70ea212b4255849f126216b44d383eb03f607fca11837d0a5e05a44838993131e23144c2917f12a606445ca437d91d2238c1be88e08847080c010841f084a108c47a852d08fe238a211c021083e1094211847f967a1422101c20327d211fa211c52f1eb1080e010841f084a51c42838f50804f008420f84250a0e15a2010c021127a009c101437d8846109425b845506fa13cc807402180424fa48c385d70b8a174c2e69517237a54ca010c4890041009e010802700324fa425680c48e2f343c27884db237d176e29c89108ad316942eb85c50ba617347a8896d1319084630a927680430084108820384063d4223fc8d91351080e2c88202882b0e7c1524211842200821bec41f0842108c2128964842312ac256849f0422162c0b4852f0846264c3b888c5130a086405d80d70c9e09042ed898e8483064422a8ce325bd0846256849f0846109445c88e10b16238c9f485db119a23a405d84b708aa3da206dd17b13210086210893d19e61cb421184250a46083424e82050e4e15a43fa83ef02ca461c67a837d0ad6105420f8021048226b438b890d0422085c3b089a91342262c23f845510c6289c42880da8ec3085c0d58423084a15a41808415083e14f44cf8989134a064422a864f144e036c4ba885b079a1ea41e9943512b91c5e8c38966848324f412093e90b16233438b8906848324f46798421084a148c010872d0846083424e82050e4e15a43fa83ef02ca090410b87170b16263c4c28993032211548bf92df095a035c462471789ae232a120c1ab084a00ac20f80190b16238c0ad901a804312ac1be893d132a06ac2108cf30e5a108c2128523041a127410287270ad21fd41f78165230e15ac20a841f0b26135c1088217048226a44d0898b08aa289c06d885710a220cc43193e10b4e255c3a280208483059420f84230a7a267c4c48455144e06442cb821707de105406d885510ae216c3f388330f56515c9f080d704aa25549a788c681b7064412088a90a9a1c5c0908d6325be210406c80db001d08461208415083e108c47688f511d22384108873d043a064422a847f144e218c42887670a9a036406d81210ec2358a4cad187095624344b3c4d7119623b4488c53711e9243648688cd0b22238a486c9110a7a24342c889909223461c4ca859112211e2e23691d88e671d4c208437d86fa1ccc3c5890b0bae17142e985cd0b224fa4555495f843e24a603b8de48f171ccc3c589290b223d42494d197121923c632886728f17162c3b893e911991dc629793e9120d1cce39987710f1614d4296858b11c5236629a88ec8f171dc41be85d70b8a174c2e6878b133214f4472478b8bae17142e985cd0b16263429d88e48ee30df449e87330ee21e2c4af88d912620f6c49448d98356175c015801925f223640b088f1062e0e6c47a852f132923c67e9833d20bd23665d888f10a5e23624afc58b0e6523c60d585d7005600641cd8159062e3f4c0d889668f171dc43c5895f11e11cce1be87331e9e3d467a889911eaf45ec4714f518a5614bc4764f4f8bae17142e985cd155726344cc896d8a7223924b3c41f084a259c28a8f0b0d5a3d6a4b3c41f08423d5c3568f0692cb47b428a91e692bf11b420f8421084a472c28a91c892b70bb49a548f1884210947a785151ea106ee05d81ba91b702eca71478b8842108c21291d10a2a) (q (ReplayFast.packedGroup 6 0x5c014801f11f6253c48a815911a6024c09f80771cad253e1218415882a253a32ec02507ce26844cf88bb125e2514499816d004a0f4c3a293b7273e1ffc41a865d2695269629a887a934305b44cd88bb05da24ba4cfc4ab1295266e1f38024929f504c4a74999841208045a1499597c6298c533852f17d901a603494f493271d049d5499181764b1a4c7d1d708de47724c6c96f03cd262e058863b05811c46083871127d61dfa383d4bd08ce18dc3834989a10e0cbc82d498781da00b24c2d3b110c1260ea2781168aa3064410e855092fb1484a1486b7062d12a6053804d018e17d431784a90c951ec6000800b029d1d963d8843a8147028c66f4621809e187e095850302bd16be31085af0c3d06160198764820304040c280808c0f181c4ec401980323f424bdc01922f125e600c942492eb0064b164655803219520d0c019034125ce00c95e492e300649fb496f80324fd24b6c0192bf5259e00c958681170064045496580324ffa4b1c01929f1258600c947292bb0064960495780324c224aac01927f1254e00c940a929300649af493d80324ba249dc01925a9033600c80cc924b006492b488f80324962016c0190059177600c85dc90331f240b592332c011f867028bb08ef3425478946a1804a00a400b86a10ef23e140ac81e103ba414477e84772092090c227834c8ef3090c1a68279004a091c014801f002e24f43f0893b050244348b2809302b20cb42f880f3035607743bc8f328fc324f4121834d04f200941238029003e005c85d90b11f3a42fc2f3832d0126056407981ab03ba3c543bcc0970ef11a864928243069a05b4123888f04ae252401f82810d4244348b294c70be21f8440c880d256210a48a2844b227125261239053208602e482b46a1807e0a0488691650d0e4a4ca6385f10a6a1a82447c2470486409c85d90b1217e00fc363888e924b04e412389251f2a0a044a0ce85208524f6121824521ce0a0485748eb8bb2171c2ea85cf11d524ee7c282811f8d24c601f888f8d0e223a492c2470486249481b832b218924961238243068640fa488cf9f1f0124260248d53051634e2481c6b31b7d082e104820a86cf08941b3485589da215247fc045171d23061e990ec84fb09ec13e47e58dca1f923d9c0430f6522fe02188fe914300ec45048718bce4db2412c2292ce1200611295ee8fef1abca6c475daa1e05b2304c0a5078116c600c82c702da4d521dbc3d9076d06e611081b889630a64400440d8af631f21d9c29924790ec627a956c869718249b7428981da323a10ad3832c0505962e69027208a0a247364025803205941a5821502da17642e385d50b9e009425484a5128a22ec9ee892f05da4d2c2bb856d126e24fc9d29586804b08542ea802508ca05141a5816d04860914499893f08aa43c486482c9225105964a584b106960ec44978165128a4e7c3ff886b0452171c2ea864b25e215b41d9893e82cb12b40b243b3842a162438443b1a7e6059610a92f502c90d260b6834905da0bc44be4349917e05b20b2c34b122210340b683f1048e090c12288bb129624bc06a865105e208943a193a921ca42d46c287f707620ecc3b3834910e20594460892a896308540b682ef25ea24ba1ead18300fa3cea1b3c2ed08090d2e10a92f5048e09149a2892d07aa24ba183c7410eb90b4e4bd88dd104a14f44bf82cf8d66536210ac8fb059e22ec10a84a7126612c41238245268a24b40b685c70baa192c169893f0aea1f8a167c21525ee0d2c20682cf1256059c46942cf925e063c1a5816d05da0b3c10c80d501e60fc412380250486005c061892b01763ce478b8cd9068e0c1a1a5c92f059e0864123824303160d9c2d8834b0b3224ea2d8c93b02d2234a206c247048a4d144964367848e09149a2818f12590d2e0b682ed01aa0fc412382430ece1fdc20183fd0e7e0dc4712894e85a71d2c9e942cf859e0b4c1eb892e85a7091c1229345059e16c44b742cfa5ee0852166d39f25a60b4a165c6b50755085610a8247048a4d140b68243059624b447d8945031e08741a58911216a0ecc16782cd121224ac206892f27e60d9c481891492130c0c493434b848e09149a2834a881b16540b683f1048e090c3a2939f0ffe1fdc0fc890910e10b2e0b682150596091c1229345125a23ec4a2818f043a165420688bb27e624bc1778829895e252a206c247048a4d14496816d07e2090c07982ed2a1e24bc1b38415125620a44694215848e09149a2816d07e2009400b89250e9a4fcc208840d1176030c10a88d3125a23ec4a280d5031e1654498950f06ce0e7c4958829924e20a44a7493191f6091405d8f1c924b091c1229345125e16c4875903b0052005c493832b02b22492183c30707f924960b68243048a3eec7d882c91f4124460b6824704860914875910105924302484c6a717e1103ea2085a686d314f44d14367848e090c1cc836906ce1c7c0fe840e920b0e7c4a04903803e090c00b9047216a024c13f8e9a82db249412182452a8205b21a5c927125a0f6447d42dd84860d320b6c92505ba05b448184b286930ecc1a4834b262d240e121824525690f561ea8926918757fc1f448c18d4e0dba412c97b11ba14cc4bc46df81ae4e9a2d8c8fb07ae24b225bc0bb1205116612183ef88b2558471d4203844a080a172c3912be10b76077866105c9) (ReplayFast.packedGroup 6 0x2bc6d44f59abaa520a480c60d12013d5eb2885929ea309540248213124a26aa7a7c7470e053ce649282129e5b00744b94f1d840e07fc0f44f1783b20734109495d8226257276bd3e91d6b4e0c2594e858d6a536272cc5a50a7d2576025895d01462d82712c179042538368d383431fc138160948cd8931332243638989100d24f64b6893c9c03127425942398d8e13c411c8c889bf301340634de9a7d203226edc355299136fe19d908692731d3c98389391b0b25a413b49cb935a031a4a0c129005904ee09d8940936f36144e589b7028e26ba4e5c1410286272a6c2c9bd141a04fc4e74d639ac63c442f08f0e9ac7179c2f68f7a9aa70334380476d8eda2eba69bc3370676415a687d47b2901341e0d0856499e704b40bc413b868604ea671c5f1007e37e266fc84b0a7d33663468316991f1b940d44c7d9296142a624c33d067e3f2a614c1a3033e00b24c4c75f0b5d22f645e89891f15308e15c81a3279a49f2606c5f500312fc6525829105263b7a5f1c3b925652e563a593c0971f123c9884b6180ce018c1094b43826a1a4c6864b3d85321eb2585c5011c012bce2f1925e95570f0c109416fa8de05bc26a4a938bde4dc2541c0471021298e37383e30e09294e1f9835d06b6276c056821294a30d0cad34a4ba0ae459414c8eaa92df119423186370ac92576089895c8b3b084c4b7881080d316740344a498b3a501a303c59d0c0d289e2ce960c94431674818455b8b3a156a50ac59d1c1928062ce90dc93b7167475a49d98b3a34da18dc59d0635197e2ce865e93ab1674b3a49c38b3a53a24d6c59d25f51a3e2ce868e9357167491f49a98b3a585a4d0c59d29e11b6e2ce86da8d1b1674346499f8b3a51224cdc59d289925762ce895c825f167409749538b3a254a4bfc59d281125f62ce93de92ef167499a496b8b3a4aba4b4c59d2649256e2ce9296927b167449e48118b3a204203ac59d00e91ce62ce873884271674109494f86e25184a86902c92971674347955a8953029c2548da88a572a742958a9a928b25144a58b770a662dca4a5c5392afd25165248a4b0a56293a49fc96d0da924de2ce81c510211e562f1879492671ee43af8d56925b20e444b8d728cdf0644337492b8a6e14b46204927987a14c461c48cf8bde233a491c52b15051da63b486d292431414acf49098a1a2a2a479c4db194923be01182c291bb27044df85311389236e008941c91a7011c9e248cf865e2a4a45dc3751891224e023815891231454958425b8be20cb412d488d865e2242354c03f1dad0846354873b04211cbe2e885c30c9516862fa864a8b3b1cbca6c859d0b42548a3fec0111a491e2626986e10e09168e33085a307f237a2344c56d25e119d668389088cbb2c2c1a18fdc8ca7004c97241b9817606e2201cfd914a22dec29c8a5286ef5684a1443698a7614e463b434990f234f216ec5030a8d0b4e4be81710a4508e6405880711161d7c936401f803e249a0d3c47b2275007e0d384a1003d04861a18fcc803f22ec121824704720b4c1a4896b0316048400f8399082623aa00fc01f0486005c49180930699048611c834911e626ac16e816d01aa069c4bf83870e8619741d5827902424e9a1a4c2dd0472091c121834906d20ddc0c583a486ef08e40d3849f11d50da632e8389071e23721a4c2d305ba007c00b892b11a60e3c32e8399012619d420142dd85a608e40b6834905e20ba44b4892113560e64477841306d10b4e0b6865305ba584c16980bb133623ea16ec34504720d241bb83a50cb90b4e12382c59dfa3c8c1968f3684731e241a4816d01aa069c00f8243002e08e40378093054a0dc416288ef11ba1d0c9d342c58486007c00b81a70f120d2411c8093054a0dc4037816d01aa00941e9821f02121e143fe83fd093e0b4a11cc24308060b7409082a7119d04860128247005208e41218245002e048482b9043065e3e140ac81dd03c23bf4828847b04824152090c07300e21214446911121d204ec0ac815f03ba078426b8f3722c2025c652913d0a06456c09082c50d1259ec8a9848f22912236039832d068617c48588fb702be135c1278ca50f6e440c3ad921d108311248824403848e100a3c4c025048e00a400f80171082024c1f381591b7a19d64698077122919761239123208a0cb487f465385e2252a25bc7410ce9100e73694311d2d0ace09f8ee4834f00941e9816d034e194415988bb05e2035425b84030ca6521c23d934a896f089c06a82f10e8220dc416878910c6223408385a708f650ca201c8bb034e24cc9ce82b302da1d042018893286611bc23994e2882b15e446d4403844e05b406a82f1004a1e1c083840312ee0f9c25b4403844e03541788787020e1d0443585a708e24e72159c2b3004a100c1f388fa880724cc45d816d01aa069c1788651004a0f4c49787430ca6521c20187ff106a11cc9ce42b39176069c32e8415043205b406a82f10176041c3c087a1125e249c4968945056608d44598936882b05b406a802507a610523aecfcb1f6e0cb47c2465d82da069c45d80d5004a0f4c1f1892f082b02eca4341a79176105432e899f0eba251447d81a7004a0f4c0b6856f12b624ba3aec4150eb9069e49681a7127d1d7601283e3125910564cf894f0eba22ec0b6824305da251420a892e929f22ec4cf89450cba249c01283ad07d2))) (q (ReplayFast.packedGroup 6 0x488a4bfcbad175214cc52b4931a6a212bc255844f0942194c6d4867926be4da41d083f30e9e1b0c203963b26da25fc4989331940e4f3a498d359126254f46e9813b00824d5478a86a91df925fe99881c712fd4db666c90f7002a29229b4c74f00c22404368535f98ba23a29aac46d22a64e248835351a6a212ac974828325994ba697483a6a2334464792846d22294d46030948b09564ba499382e10c1a08349a7d5b72a454ba62269429181b12aca91436d87360db22b7d34d181915462b7855080334d3400c423f844208fa8ccc20f233143a616a90e892f352144bc488d89fa2232348c69125d1308e0738c2294c71d34531534daa7e007a9a4c55309fe170423380230b86134a99fc08f0112024400f802ca67b192432384af003e17724b4c25512d100ae2bc802a93b70fcc4ed53358c5e42ca11fc6512959026e11f809a83370f940cd4a519f7244548228a5122451aa62ff86a8a663224c093897ea65f0cf419f8fea81e303c41094d25808a34940495065804255ea80fd523275a5162807c4eb203d342e8078d0aa03f13c480f45878a1a14442c384d496db44f482483431f7924c689e9103209224c47de4b67867e0ca48324b5596aa2a74618838b16cd2d565aa8387070a293a5aaca8507222d52147c28f211d2afe55f8b6ca3fb1d64402842889f3138c27c91fca64b006c13950bf84da499a633d42916fd2afe55f8391072e319a5b6cb6717120e5452748099012191245dc8bb16da2a141b98a8c96db0dec1c38c2696bf42fc1094b3f8262084a437cb5f16ea2db459f886f16ed4c5e01181a327d94c26a6482a6a60b223c2924ed38e923946aac867c9c933b4c724846b1ca13b4e23c846d1da542be99f90af269a0df27acc2912149115e22b953a929319243a48949019a4f926e7cdcf1eb21d243248647127d4bee5338bfb072a2f42919c3a5212f1d2412a8049048648ca815d0970e7125ee3a7897a9d0f05145f9413b827204ea417c82f062517364b694d8850b09f48228e71050a40aa13ec5cd04fa0a441478e86a5d30ef418a52e5815e118a970cb6104e54b5605f80c100594b4e1de89c2a5a3490c8898d371f754b1e1d09474a4b7496c5ce52c18a7a29521bcc39106f229621c9c38507262ec2911c7f729b21c9c358894924454abe37287388f9f01343e752a5965629041bd8b2699eb09541388969809225a263ec18b2b4233d21bbc3f718fa0ddc0c55297979a14cc52e52938e92482c1384ad38ada15e4569528189a2406a1e5c3cf033e33641e5527b87ee2494016821302620dba85fc1a12c953e760118da8977b3e7485b8bbd217d239647286d0948f291c5b34e2592ee38925c2c5790aee2b3a5a9cb850aea2b524a7c94f28b52d365a48b4d16aa2cec4378b52871b01047714021804249ec1c2838d154149ee93d8bb08c231aec30851d182e2474293dc397072629fa93cd5851df949ce795846d227d49b6824913d065a440a92fc3f50425496603a9257825e1432166c0dd059941a649283a881733e6485680b920d10d7e1af8178a47f1374b3d523d8c721ce255fcabf153948de2bc8b58a46709a490552238e921c0a90ecfbb068644c2905c6470c92033487151f78d6605e28fac25500921bd46c2451b8a3614328f9c0411f0947b62f69556a3cf0d7c1d2510f9e4601f488751d988ee44728eac183030e395a4e8c21f13a14746263852296c724941d04a47948e14cc5b14c1994ee306460f51cb83ba42ea8e4c50d2036298280fd00f203d46fe053849ca37b1a3c28640a38096028a8d3c96d0da125c605f8970a33304b466c51978e9219f28cac6490baf191c4b685d69fff075c7ff518b935a032a49ec01b1279461e9ad8276a2ff1a3c98e51799022056446d9178a2f70e641564fb5887e3ed28bcc02301e145c65b0826ea29743ac4d681a8a26b08ac0f3510584aa012437a86fb2b8643c287cc6f70dca56ec09950f192d226aa876c60b29b132b66568316a0271bdc80950e9857a07fc87450eb8226043410950e9928617244d550e58c8e1d2432486f521c71af439c50dd87f20b7c93e80632161436e03182749e5b006c7965059a0f641641978f88a19f50842594a53880e294a864c3e3237143063a389a8a1771f149534b518a662b42521ca4316aa14cc5a850b59486576c5aa50b192d209d2169d2b905a513e627c837ca15f0df427e933e917730c445d8a9c9e5b00447965097a7ca1aec2ee50958ba20b0a843c2650bb941fe2958c5b98ae316c2998a608a5714ac29c852f18c13f667ec8bb0a0bf114425093108ddf088c4dd431186220f4437785dca0b70fe430392daa07f03f4040503b8c1611427bac4e709fa3dd2818c12f26393bce7768ef909ca3bca809c6fd0e7130ce61990129def3bb477b846b1de140b609781e30a15403e27984f509de480a512c3e90df63364aff46bd8d7a1ae42ee48dd944a2372800c1c713b13ffe6be80c702f226b231bc6370e713f765d88a8195023f6629e8c3c9faf008c9804fd38fa20b7a7e8c6310bb924f6011817885af0b5c49e4fb5a78e12ca4cfc99f03a6071c7124faf81de12ca056c3bf015a4c0251ece1d147a29827d1c6f50df61ce27cfc71b05c53de67bc86cd0d96478a7c1cf5d02a13e0637085dc9ef3469c36391a49ee31c14393861101993da62e883169eb7) (q (ReplayFast.packedGroup 6 0x1acc5cd8e250b3e02bc0cc84d50a1a2a0a484c05d089e49e41f98653095a1134a1490c7180a2e2c4844c0586ae1aa25c5c1150b3e37f43544a838b26378248ec63308c11a862e8846080bf11dc227911480bb017c02e8115021e021c48e8a510d42036c36b90648d430174087811500be021c48e8a51008e360c03a815f005a135c350891494a30e9c1d083f30ea6104454195f52001247602e84ad089a021c02f8047022a043c1fb942900ea057c01684d70d42247202fc44f00bd232ea8285d12cf1017e465805f00ba12b4aac93b10dae3a141d083f30ea61ce43598994945b2e8c52b8391164928367df93512291254e28685112166154c7e048cb80be017408a810f011a021c465491ba92a19d2465c4d70a1a1b5ca4a812f005a091c350813b1235017e227805d095a113402f9359151650a416988ca91d75744545445d826204b492f831480bf113c02f4297a5ee0eaa116cd37208a3ee41a1912280bf017c1d3850d1b4a4ae409d8bb08127155426a405f87ee017408a810f0a1a04bc0468087089a12b4016942911d5017600f8931089e0a5c1f9845d008e4d0c9a38893012608b402f805d12a6266c0e381c9261e104438f8753074e0dbc4ffd2b30a0d232e1d38da517622dec9528fb922460cbc87f445d889e117414b893111964d645d383f3141a1d4c4ff48cb9196117414b83f3089e24c4288850d141a1d4caac95f5106646f45164a2b867a445a506c3a71b4a2ec469b8a509197117414b83f3089a113c498802100de4d64465875327621b444ff895b0d5e1acc5158a61169e30945068c3f043e2e2c6f28eb3180928aea0b851091970e9c4658da517620b4c09d46a982761f8222ec44f26b228ac2269429052e31741f9845d1516127c2098757278e20cc125835902762e9a22eca2b089a50a414b844f07e624c4010851108ba1d5c354857f237a22d4419445d896611744194a2b889a50a414b8c5d089e232e4658a8b093e36a46e98bbd14564a84a9e48cba66a3d9c6e98bbd270228aa0d3c8cb1e52069c89b48cb919611d423b8f349197457c23c8f30852f0a5c4658c5b089e0e2c1bc93388717575498390c0870b0e2c1c28a5ca22f0cac8804c5b852e3024465445da16614342e8845d09a920ce62d88329197113c1d5906526710a5e226844f052e232c36b844f089a0a5c60488ca9b47411c65291249197368c2a2862f0756419488a8f25222e25cc4658477223a541438b911b224610a428a86852c5544662fe965f10090a5e22789311bc24e2414b8dd3008e224c0e481d52926292214bc44f14564e5c14b833722314e5e60493898756419488c52798756302674283a0971749e45c5953d145611b4604538186861f829b8c9b705ee28f29b7c62f0b414abe3a692ae98c7318c28849ffaab2336409d463787e601544ff46338c6618da9b6c3f300aa33629aad3552b7d4da602a93a30ced4d7e010951ca6ab154c99b51279f7e45241a09126936326c461f4d379a6e3e1419c8fcaa6a30d0c82553318682415a940d5191481487602a8a009b2323342f38d9092d74a04829465f8cbe57144b55153aab2441e86083a0a17326a48584c09850242e25abd21d208d2cee8269107065a454a508c12b112527fe7d193f293af04a49cb452b804224c4329852a85d30ba45ab89d705e22cea174c9ff05d20bdc60449ff94220bac4ff436d8ea61ad41b65329aab21d4436b93b125d326a41d052a587162982950c343293d4a067e3834322c91d762c88506827704ec3ae5273a3563d0a88fc043223d488e3a886d0a1c71134700508babd2237c17a8402990f0fdc8714297889a4464a9e86cd14560a5c2f3824d0f721d7c30e85fd24e644ca515cefd209211b48264947928e2a2a46ec8dd05ee28aa62dcc5b27ce3cd262dc46b18b51cee39d952484974c2c125873898b711cc7944bb3a706312c385437986f24a9255ec9731e5200ec82449738086422a295c05512e61f1a1bfc52b18b50de61bc8bb306fe2972295c4d70a56251417a8ab5990e2ad455e4c878a5e321a62dcaaf18b60bd44a2438d807a0e3288fc03b007e3bb284cca6917de14bc5f450899b3a597468d4fe7aa464744a2c4c95ab5a0bdc64a4b118e1612ca501ca0309e213b489b4a39962a2c442998a38918f3f9c46384f522c12e2e8449138945f28bc5c54da5933a447c3639122945f28bc17582f7141128be61082e9145d28ae51582e92bc12e2e6d28b8aa11700f477e5089a16e0a04824488d911a410a81ec5bf2c790b86a4580612912038c1704f2d8a6a2dca498c01526511aa6288850d0afe1352010c4af0ca624c435480210eaa4c4c9b5903c98cf135c9404021895e1aa425089310f92113c255844d0ca600843a7936b207a19f2010c3ab0ef622bc0108c669e133f1c829832b22191e36925878c977b44f48a9846d1e6d1aa649886790cf612bc25087c9089e12ac22686530cca5114a538f2d0126005401780471e121b0c36b935f26d2499c106808319b24cc4354813b1ba51aa69ac953d177a394485b90490d523ef25dec5b70bfe2ef2784c4af095624c432993010cf2511479692e9294e19ec2269597259a0a0c37390b09ca31794950842897532ea4728908b08e23c12728c46908da3c325d4cf09211211dc84c4931a6a21d3c72893510dae4d44257801f1262) (ReplayFast.packedGroup 6 0x4c8c2594b679bda4aca485cb6712153ffe74190ab051a40da7fece83065239ba7e7c0bb02093f36775846d1fe13f06236909e9f7f143495c88bc96cf2d9c85383252339117622e831696bf18bc2498b5e988331042978a849f27556466c88bc981f11b423c921e94e3300c607838f14e13dfe0e889ca991f09c44b486e704aa0124138826f22e225a400d801d191d23be97e8ecb08f6391218dc639078a23bc18d4f7583c24cca779cef31eea56347b14f4b80364c027a3c9f901762bb27a2cf4506760c8c7e74f459ff60c848bb48af915e360a796c12913853bde00a917e9d8f47647924e6b818e006c7ff4e2594660dec56f4e0d88f23b1a6f4c0a1237d3796aa289fc95b352a491e94dc95932b641c18ac896d72dac6f2847708f247026f2cf4b08ea3d1a69bc6e707d1349657180bb13dd2aae6798aaa9a170ca41a08fcc938308644e049af844e08744d74cdf855630125b5d1b3235e11ec7a14b459d7e0d0c72d492b8d1e1332455c8ab13c90bb65b582ed168920262f5880908511a96a1486a4850b2ec4495828499432ec429b853b15093256a8e8da4980b1b5c60284ad180a12ac209951d129e320e6d28b38984b00746124c6591662cba544d1d51511317e2568de898b725a49704aaf8a3e40c2550c087062d249e0e18c3308a119be3a0866e8537490c5508aaf22610a164938bb084fb198438580ef2bc505960b2828504fa0a6a5f3cbe713f1315e2ff8ab698871eb47364c338e72181c3604b9b97361142612c01b03522d8260ac4f109e63faa609cb6125a92deea148b7a923301dc10f8918951b202c3638cde8f070e0454646a59cd6149a34fc075247116ce35285b30d3d06263c181888f1f1e3c0a64c098442553a602c6d7129e4b325f3c9fd0a7a26ca5cdc4a3088d2e2e52b807713d12dee9298e6b01052cfe94392530a42148c3068e6a962304c41e74ab59c1a41b2557c339208d28b60438318870b28b41c292809543490c889455599b24ae4094850a804f009c2aa832b068643ba54dd00f1a15288e77a832b1e79287650e89bd0a6a288a528c4dd09ea3e4a524ca492452137c8114a4989ba13d480c4a2f808e07540e48a48940f3cec1968f6293630cb48c1495b9efe5814788440d881a2c524a9c95312b614b429a8a6092b72a842978c5e92a7319454d853b18ad252e5e58b5917cd0eee1ab83bb0425237619f832523092306848832920b922f646088bc8a9b06442a6431183b6073c10940938a22024c286405d804a0774b2440218042044402e42e1895e0b8433b419f833e0c423cec33d199914ae0eb81cb042513e66d28bb0836b0c643ce89c2825b06d492e41159f7644c4197910081734cc47c24087825a2cfa02fc7ad208901766928021889e00841f9805f008e021c02e80b9021e0454141c07502bd021e010805f18ba01740878115010e2944af540b980be011c226805d010e12b405c9597050502e602f805d022a043c043844d14a250a42569522811b090c1ad859c80bb017c023852b00b900862278021095a02e2010c0210dae3024010c05d0042422c1d580b9089a565c043805f008e0a0a02fc44f00be12b4046437da15e0df427d84f88ca71ad4368437f975a14e452b42e180aa150a046c37f05c2023402f8115021e017401086d7276255641d083f30ea61b444ad86af0d66150c818901b128a194c1758a61182a14cc609437f85c2023402f805d089a0084863942906fd0b86a2c808d811a0b8436b4555a0724102170c05f05c204541f9810f24ae017c04682e1022a1d4c86388dd07e6043c71295590a2214342aa894a91bb1d4cafa450f92025362170c3a11d0a023215cd1ab0a1e49cc2348f44851f2eb4aed8a56811b237402f84ad010e02344a982838042017422692cd2a460a0c8e8824329124c9c170802d0b7e0ae46258dab051d237602f84ad11b90a3e147877a92a7017c25683a711bb1134acb405f80be017401088dd260e575405c8c5d0ea64b244ad81ff05c61f1a46ec05f0172104c02e802105d34b3464a8ee881734d7c02e405f85d22374010805d00be02e499489310ea231749b6844d12a61b0c36886af263a406c4d880f510e63e542fe859f0ef200f4728866d1631254e02f88dd19064ca2475cef7186611cc23c8ffc91bb02e417489948ca72ad455744cfa6c60a4c65042e980be194c02e844d004250a43598083074207f4106875308221f1c02a89db24f90b9e6238a870a66310a05cd49500be24c4aac85110a1a02e43a8857f2bea46f426a40b980be5564a4a84d71262194c02e844d00420b9c62e875319b257d44a980b905d23e5407a859f0ef211b446e42e79262194c02e844d00420b9c1d094290173254c588405f80be017422689310ca600841d39429075623ac24f8235278e1d5c05c901b172a133a05cc3ab07e60e9c4d88a61068a02e41ac83550496281c7968b7a817303d47ca859f0ef211b446e84791b5202e246ecf91213e0cbc830459f8526329202fc05d089a24c43298021074e50a44a98f67074e50a4259870b145e23745bf405d80ba008c5c588930b3e369436b8bb125ea41949218f252226017c0f0911c9717167c541cda50dae08b45d8459fa4f201742cf8023123b4bd44494909923a20ca2cfd27907e6017432984ad022a113c06f802312120e9c3a986d10d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f455a9241074a111405481630e960d841ac835707ee09e43978a010b02015416c8b0903324cdc1334199917a2ad41d29241262a0c340d1819882c72ad445e874b248216ac38286e50dce2c241be95cb2b82489a054c445156a22f41ab82790e5e08dc24d816301523f5c18c40a987ee0f0c18682130152066699f82a682c722f43978b6706fa15c418c95c10262058c0cc4571ab9637b420685710331126e1ac835707ee164c37c8a0106c20b645b38ded063228b401181312ca2126c23244459ece2ad445e835906ae0fdc3978237088a18c416c8a010a210b661fb82d9176a28b216cc2d91285111645e80c90e5e11144eb8318888b2ad445e8359003e4c54186820703464cfc028802d12ca111404940c78aee30ec61e40b181621f4c0e8804b1afa057c45995f703be171482080b10fa6031c0e8804b1afa057c459828e818f02c43e9804b0e5e54dcafb92f527de495418e81d1009635f40af80c7014205143fe801f074a363c26a875c8fa71f4c97a8021075630123e9d3e901621f4c46ec8bd051d1f4e6be872f062e0c649f794472a6e023c8534267ab82368a058d2f50162547401080b387560a6c4a78b24816302c483d916901664fa414740b384f2510c28491bb248a4bd400f831d12160e941b7826104ce3a449e582c5117202cc2a395c124da13dc8af40b3858a135c0ab8155005a02cc317864b0bea457c46e83298652410a058d07b248a4bd48b4872f24aa4fbc3e980b12a3a00841d5829b129e42d2058c72f24a249542e280b10026011c8ef40b19bb6262c05889551d65376e25990e3093a429c1568ddb054d477e8539444a3231e2c8318ba881ef098407b4ca199423f72867c261219d45a60f6907b8b1e1644a2c4e7392ae49f26dfce7317612ad655a8331866241ec6df8f8aa0f70cd41998f9a956b2ad4646d32f20f60d047c44b21964215d464650a38042253a144c579232105ce044826702e60a2258fc5790ada2c7a7fdd28d0fc10cc619b833106723fea7a2cf4522d14206228849f088d39ce538839514d92be657c83951469021e0438312987f30fc739444388861482528ca512146137c7cd41999fea42041a191de816706640594a9986c20c52391c62d07ea1c8c1e5836187ee0d64510409d86c202724a8c98112a2283c3288fff153131ee1a18e6c95ff494c3858c7a8ce72bfc339954ca4d31a4487b90f0a3b7137c27a91da8f1f06043c7525f8e960334a8a525d889250a28aad1551f8a13a48b05041803e112482084b2a4b349a47995257a4864572924d053065a4432921cea520a24f5c8a14e0188923802898d12d0d8e44c291ecd0d0b96353a913d38b1b4525de0e981c712ed487e5088506a4070d641de8738a39f3fb41a191ce919f4d6446751d9a272329482951d587ea0c4a831c33f064a418a6c7c3f702ee1672467c13b119e2ec4363913d0d5a415a467d1391f8e4594467910c82c7058c20641e593aa079246fd5e91b1e237a4bac01f1a3e25d2756c4f10319306e048802098330a8c01046eb8e964e4a03cc03500f10f3e28391c109a90f261e483cf0dd60c5a503cca5140d26fe766832d1d5925964b2927a8a5b14b44df4a0f9832306c5078a7aa383509c28851bf956237828decc870749363e412889492e725cc2f7478f8f1e01fa417cbf12156363c74142db995e289c16d882ea3574dd41a65183ab420d328bbc29f052639f2623d5311355301e1cc9308977b0d345bf4587a4b2161a57ec399271d29d65de911a941f14c429e8a748e772ec46038afd188e1cec507516f87e64abc2c28508a2bf457c89e516d853e0a4c73a515f88ee458289bce6301fa3bca88dcf27224a11b489451178ea2469a889d3831b3a1c2a0b7c5cb1bfa05ba16bc24504ca0b5a880c32920ad431e153839d299142ce824913905323a72515c355195d0c9e1938a2b2085374e9538b13a872049409390ea8ae3414419f8ca522791036589857108192d0653b807716812ef66e98341177942be77e8ca51e51429e13082a6a13f09dc1ce827298ff09540244c59854e0e744d54a1f98da287c62c820318fd424624b8450a1170074686506d854e0eaa830d5a108a14176aac85b18b6249f2814d05122ba0a647524ffd815636a27aacd6702be2494094836e8d573f0422843c786ae0d641e3820b042506563558194987f3d5461f83291ffa40a41469066a08f127c96e4c7bab4209bc63d806309393c0e6529202984f494c45693108f173c0c9248c2708da1e2c196916ea083261c24e46638cc61ce24c3c0e9130d3f0651095710e7139be81c8f03118323047e0832920ce08e47375039994a237461345c58e4217125a9cad316a5237665288dc8a131c7c2844fff934e22527ced35d1be13e3e266931d1f3a3e3a7aace73187e3ffa3c5c78b1ea917bea8385ef26cd248e29c8922a06f0cf419f90069acf004c6b3466392d2198a7e0cfc11e25321664290d0a01f03343824c27a0fa45b419691ce962f30c46138c07150a08fc62343c784260f1c51649cf962e2c144e78203161d30fe192833f1d760a648d04c37985e30fc0a98c3689b700746a744d989b2136a61dc56d18751036589840c988b1c7c6224b1d875221569438a8a89b7215490184db244d15c62b8857b16393116393872d205515de2bb857118892d9e5b38b08a003) (ReplayFast.packedGroup 6 0x475466c48c5a8f21f8a446cfc522160cbc8b047e3974a2e345d587e31741174e6218e9c8ac703240258f7e86fb0df48248fbd250a440a1bec7ad111a415a0b7c96f0ac502c633c88c5267902a699b921d06f901960b7874729b2194c35983a1015201949e3802123562512032c0210dfe02a40b794d90d621d1c32995b307421acc3fb949508a202c49f49081046a057400e806520623e4c2e940b1815205bca6c86b3128a05bca6c86b10e8e194cad9834c815305bca6c86b10e8e194cad983a10d6655649d8949509ae02a453187050a2247042aa83e71a2e236c44991ab1fa64a644df40a982de536435987f70b2216140548931112652aa054c591186605bc3a386530742291425986ff29b21ac4ad986b30fee114424780a92356290a054c0a924a202c2619c16f003e46522f7c6850bdd309e4568510977b416c1714bb5990e0e9a2e9cba70ba62c925c4c0d501ba27c24b2cf771c9a0a6478648ad8dfe017a0b7c16f075521be39781628f9b1f345f446f18c5e1f242308da90de24c5a0b7c16f1c7e008443786ff115a345c97a83e327aa4c042288e2d09664e0c3e38de0915b05bc43786ff1c7e008428884511f6a2a2a437c16f074e0fcc00f867921c905be02f802108a24f7433c84a107e6007c1d3886f02ba191c32488e322de1af461388ad140205bc283486f874e008422893db03fe07f433c867b09424bdc00f86470c92238c35e8c870c1e4ceca3790bf0db62594817834d18ce21ba446c7ad111a3e124dfcde121fa26fc4e949a7934e28da5b3ca210cc52d6e35e83a4962312ac5454af98b2a16642cd8c7295933d6476c49bf975237846528a0701fa26fa554d3e902b92a9e4b48276950f113c1564a6d95f22ec2527d039208644046d149af85260a7c72a49a39cba3fdc14c8f8a80ff1dd4005807e92f73f347f648e387ee238a3e9c2090fa50026143800892eb52ec4ba478b8e96545235dc71d0f15067e014819e88871aec221496587e64aba4aec3e31a8d255610390e892a3173c4bd4941848e2502122c2451fa1250e00f84af134520a6414801e926f090c949491f8d0a48fa485c11322950af615e895c84231664108490784324df23b2c4190ec9238e3a4920a91bf1bd487c48c184863d423e9c1fb126d1c1e05387068f171ca49694537a5ba0aaa1b4d5e911be193c3c58369155214dc553478b954631bc29e8c708ebb2ad49e2831c8e772b2451846c185c63f4c103931e8aef0f64594457182ae05540164317862e2c4418a449b95b60bc457741e983d2065c0ce84d4892b2bb41ed8bd087072e245ad8383149d11162ba8aec881b02ec4f9440b80aa3f4c74841ad8c6206b49e54331a22659745d9431bab962fa45eb8bcb0c9e3ffa16cc2d913e50c6618d873885b32f5c5e58be92ad2080a0d1c05505be3a42059c9f917f20be45e840b1819230fc133405f80be02cc0d180b102ba291416c83a709664c8ca9142d9ac4202ce0d1805f016254749bb80b28347068c02f80b1207a1cbc31f801f02ba0cc41f9874d148a0c64b10839924a2104426581fd03fe0b6420581630e4e1bcc37284b3258a0f3a205d46b21c2224a16cca4505b10cc602f80b102ba068c064903d003e5604198874b0b16066424f83191be23782198c1a3051d099e3c590631181068e02f80b1019240f4397801f02ba068c3a5858b2a2a066424f83190dce37c492a91908347017c058872f03460fcc3a682670662224c2268fe68663007c81e805f06321cbc92880b1019211440b184b30de6123c8c843198bea4de4807426787320ed4205831d03f649549e29315002651120d1c05f0162068c1d282670546234c0c5952284cf02c402f81a3074a05741338503052f4a1ca9142678162017c0d183a507ee032485382a708a20d742599323092a123c50091be83470c7446982ac82c711442598495087e30ca054c8bd0a1a14447df89d70b0a4c8c26a405f8152017c0b192f72b7a2ec41d58da482c702a455a829700bf017c0548ca1117a2ad41d3835500420d34201405f80be291402f80a902c658841d390010fc1058e05488bd156a0e9c1ac835706aa12cc96280211779017e26b80a92a3a0eac83281630042445455a894f00bd02a605492f704ce068c6504267815229140d180a90e9a02c481e872f0c7e099c2fa82d927f60062133c0a90162068c13383190662143495c84cb096610fc5d9433183461f8218cc63f05b10c3611189ae82630c5c18a813126290b665d8873b0e7a577429e8a35150e5494536426784ce02a20d1c0a903460fcc05880c9207a1cbc45e8ab507320c5c18a92b9002a008c0988a63262a4d846d586310582177c97b85932ca2238c3e48eb3255e121415186c1246a144c21f82d9277e247c7318ef3226e379470c42d996da25ac99b9127223210a2133c74d2831068e39788bd156a0e6418b8315257204c498a8dab0bea1432054c0a902c6068c5d88ba70a76295a0d1c5f502c610c400a864b1b5602c4397863f117a2ad41988b67062e0c6492083611bda4c543a5840d040e3e7c9438e9112a1058e2fa903d003e497c147903d003e17d492f842d0c9618bc38d88bd156a0e941ac83f71402142c09a9040815302a40b1958126b22e9a0ccc74b0b02241a0b1cf67051e02a605888bd156a49041d2844501521d2c0b185ad0162)) (q (ReplayFast.packedGroup 6 0xb40f1812f0a162652430d4cf054e1d1c87842cd895a0b3433f863d854e490446e42cd854e0b34920863d01c654841f483b92ab24e8a31ec2cd054e0d5434892412a6218f4119875121e118f615382cd24820d545a186911456431c1dc8ac110c20a9c12184a32ab218f2430c523132918f6228842b0c7a1d1c3fb87e5262e118a166d531054e09e459082cd01c63a24a90823307d2230c15d82d70bee10ac43042cd964254c415390c7059a08cc62c860d24450b3691a8bbf02760f4c12a84af09462e8c5c68baf175a0b345d24b21854e0e9485384ad16412efe25780f310e61db2590cb1902e60a3a58cc4af0eda2efc7ca866d0cb921ce6de8f9510e603e46db8b18963f2c7c590486187a62b041b8844910c204ec9d88083178e566a430d23515820dc44304bc78ad62f1a430c6c301e64ec4041959b0ad621845e3d07f1e7e310461e48619b7a3e54439886101f236dc0c08f9883d307a42854a5b8af211124e0ca5b178614f45e345878a223c5c4478586891b12344e08cfc94eb570453a4c37895e3a3a619c0b1030223aa12ec2c900b6097231ec63d0b9930be721807d1d71309e2569458981f12bc2518c0d88a240f42234bbf895e56b2367c7150d9d2ef69ac87cf118d2e863a587029623460c22840b19c9202c2263c4c721652b2608b81a70abf3ff46f0420b893a02bc2af820a954312bc9b44a75a256449423491288faf1f5c5f4465d8cba468c856832b2049293e45e8a4e859b19441664577964a15dc5614a4fa68a33f2430cf951b7a21cc48e931a8abf157c2334635804a033443043c38c6a1ce2126c3c3010d01e612692a900f1290ea2e9121238a0a4c83c45598ab24b92509cc0f08e647c24e0cbbf07b22b8a4bfc97f1ebe3dec23a8f7692ff25fc9028477245925fe23d847923fd1a762f1869c92c745dc564406d86aa01b248ec5e70bc617848564909a3da41542f0905291d33ae4740832d1dc11bb6918832d233d11162228bf28ac351dc62582c30dda1582387c70f1dbd239e8499217065a4632437d0a5245e0cb48cd482587e654c495b91708ddf12bc74546c1904a1bba308c8250c22087c50b4137841a04dc4c341c3842e27020d4c3590db503c607880650e921b04ad587030e0214040f0858b00ca3b4c43783a5046e236c25083f7250e4dac33e9179011e070a078c06512ba0fcc3a487e50d824bd49ea88db2b561c0c20388e713ae50ac79681a906ae196432d80f091cf1d2403295ab0d821c04280801f262617dc4b1486f91d20eaa360c0651da614442c880c90e921f9436084a1074a0fdc43746c18d8214443aa80c92aba4d92360c0650eaa0fcc25086c110df0d3ca3e89088d831d54631834f1065095e50982571411184641286ef1539095e12b89e48abb157423144c7a2da4332058cecb1d8611cc722406581620b3c263816300ca017c058844d28520e9471f94588b1f2d2c26c44c782c6019402f80b1089a1bfca1491d10a2224741d241ad97620b4c36381ac86d3008c263930485a7414c3d69138835b44f43d69056833350a416940658162058c226963b28520e9403281630162113433c83f3003e0a8c30889488163019413c816305460224047886f073a0e7c0d6844d0fee02c49d886c1093e4fa462f815d03321bfc2c783691bc106660cc84cd1be2406cae58a75174d1b060b1806510de09e41518089011e0e741cf8995035b11343fb80b10e8e007ca6c93b10e5a1cc40e481ad0dfe141c28891c1079e28440bc814503a62d7cafc41ad89ae218436085911d2206b49a28a4f19fa368a437c8e727d20324032886f16221cbc3a5849f00be22b471f86f50b5a0e942c781ff098a3782473ca8b10df058c606952327d2162c90f8c268d570c947db458f9f1e3e72262c0552a523a421bece5718f63aaa18dca4313f9085609d837c818f031c6178b59187907264eb893082c701940b1845103920854a6c86b3054e411c4ca42678c5e378210ad4d90a121acc35887f7079e0a9c8638b8f042a02b49ca41c982c60194a6c86b30d62524c228839d04ce0c6c0ae81d5054e431c0e4935b25b6276218dc267098a058c032839f11ce18fc1b893590d56127c2c7831a8d5713149ac82670ad6058c032839f06e2252a133c6ff02c60194a6c86b3292611443fb839f073a239c13c858b0b2212cc06482372122123c550826712fd13160b1806529b21acc22893b10fee55643a3839f073a239c13c8e912b022ef48238b8f132a1bfc26b85911f7e03249288e6e86d32a6cae5416391ce22b4032805f0df61bd45d081631c7e16b41d282010d7e429c35541639742058c473837110de0e94262932306d121be473806507320fcc02f86f50df621ba5d0c8e700be1bd437d8163115a2e8424f8e3f27221cbc7c780c909b23e74ae58de09743058c545422f827630da0b9d2410275058e47388ad00ca058c0b9849f11661d2c02f83a50e5e07ec100822f0a221bd49ea8da91e420f3ca1486bf214e3f020b9c16311ce017c1d283f711ce019425981732646070c153835d1f4513164738e9100ca433c1d2416391ce22b40328a450e9a017c37a85072a4613141cc83f302c5290eab18bfc86d318fc1b449bf8d8e49224b7cee51e6e0cbc79146ef844e1bba473c065003e191c3248679054e11443a488e708a2417ca65902a9263) (q (ReplayFast.packedGroup 6 0x5ca0dac8df25ea0e9c0ae8013008e012c95b83f32a6208c456094e7009e005425793f30e9a0f8c37a86ff036a316c0c5836f0d7236a49ca83ce91bf12bc027804700960fcca9882311582539c00887532bea30323e9c0170052057a0abc15502ae08c41f98961022e1f4c05f8f3891bb0c4c18a8023212922ae2808b4a8cdf2cdc5998ac30cde2cd21c6d11f0719188e54a862319c921ce66a84771b710976302825c8f5b12bc43987ad13c921ce25784ab13c11eb625787ad2c7627723d6ced3095e144c45546f18e720d645134673806a3442110c2211d4d18d68868e970532410a179c2f31585174e1ae82708ac33bf472082991e650cc624e8331211106ee10c81ba8a372d8448043c386ba0f0a1a5c0e1130509360268996844306047e3419f810e05cc11084af033e009428d834b04563a241ce903d04990d2e0b9808711b64f5411084af033e009428d839d0e5e4944257903d073a54c4153931f04ee4c041a5451b821a044c6e981c500ea304c153419f895e021c0b98221073a0b4c0cf903d0456174a0cfc087044205cc257903d28d20fa41ce872f24a2067c37d95f511b6303a0cfc4af0b42013c2fa8631033e0562169c1dd1ba50886110867f02e508861108173010e0a5e0f08223a762566a110c1730cfe021c0b9815d11b651a41f487470dce57d4380850529b21ac45cd41ef84462a141108c30835b15c454541738a3612bc0f7903d035a08c41cc8172835b07bc28d83a505a606b411590a7095e54c456082a703d6539c1ae86f90de62d9a0d6c08727aa07bc1d290a7288a06b44c082d3095e18fc28d9531054e4c54920835d052e15842b58a010c9a015458184910ce6446a2b0c29727aa511498a84a31b524e548c888c4852f0b7414b42d3874a07bc25786f50df6429c16982a6835b146c11984af03de1d2c253903d035a1bcc2d641ef984e07bc9f983a5095a021c1538561074a021c0f784a30e12140494392dc8ac3188414b43698b161c220f7c51b158254c404382a7048607bc4d086f12a4107be153851b010e4f544768369255615840f790a706ba262c809813283df0e944aa81ee8ac34f5415392ab0c42013c2828561278a4ccc6ce89db074a429c31a4369810e146c15388db2a620da43d6839906aa230a3d6c2a7158254c41d2823108124adc57e94e711be18f21b4c087054e23b4121804f0a0a056499983692a451c7679b847922791bc606f85708c6b12bc92e87e1156218d231ec73906ba361231ac2c5229a11c459d45d39d12093228dc51b004a021c025810d0226374c3e98213017e24949f983a48a37472c04342b197a20ac45fc42ef925e0bbc41442e7a8b20b3c4ca42638d8e31da117d1cf20f908a673f81811f2d05e627f8430810f021ca1d822882e74adc126408782e622f4114839d17620e640bc84ad010e12bc15390a706ba1db411784af0de61be4131422fab7e14445404229854e05cc0bc93f3074a128ca6c86b325b905e60b98087095e17d42d0872f1b5618b40bc943b062d05e604384ad02e612bc2d088bd02f20e741cc863c82f312bc81e85f50c7e0dc41538fdb27e609dca64876d074a019c31a80830ad605e41734223844608a453f4173810e12bc153822f0df61bd40b982d386ba098e2518b6682e7021c257903d0e5e1bfc0b99531226a0a9c117851b1356006c00e8231288a34344614173845e021c25786ff04f203cc0868113054e1bec37a8263299e0e641ce835d0a56462c7d18fc10e36015402685df2b7e05cc16942638a360044882422f845e038ca9092b7054e098c04384af1fb6168485386ff0e5e0e941f484a30de21eb46f0422f854e098c04384af1fb6168485380e30dfe0f4c256863f06e2044c397845d0ba61c74a348511045e1eb602a903b1f4508beadf822e8e3b038c25781130e5e11741d283e3086e4e8c02a813b051d174e07184af02261cbc22e93830cc202b421b8fa321d6132ca2183a50f8a47da28dcd6904ee18347d1434ba14e4adcae393a2849b311c15341ad9d1212bc153953116ce0d744d54179895e2c5c5ac8a7f1806088c4784087835a4fcc0bc84ad035a08c46038e8901c60e64a2f8409059a1124147824d12ba021a126c13b00aa548ca2c851b0e7105e60d683990462517c15380f302f254c491a92b7022e25541a5824d145636842049268869712b4147424d90e604ea0bcc451035a08c40bc84110e3a4bdc086839928be0a9c026828f117a021c126952e82f306b41cc823128be0a9c13c80f308122aac256817924d21eb41474179895a043425780f3009a570c46e90eb16c20d2c2189199127605e4289828f1b7a3e5409d94cd2b5a00d42e94aab88a20a9c131810d035a0e64118945f009a570c87584ad155606646794aab84862aac4b892d512762a2a555c04d0f8a265c0bc872d00aa148409d8ca109fe536a3d6cdbd027603d401b88728ba700ccaf643b38a162a2a169c2d30ba632743d683b3226524ee81687c491bb16fc2fb95f3135521867498e7f1da2399c9768ede8c131e5482741ad895a06b433f81ad0c790936126808703322d8455542cd8e5218249d141ad854e128c430806b089243b416682a704f20e9492094cf214e2c648758173177a06b2430c2cd02260434153824308a20134ae190eb16c2533c1d293b12ab22184a8089971276) (ReplayFast.packedGroup 6 0xf4c2d681fd08a201bc0d286f5046e28447b342378bea170423086d70826170c7c7942914fa0ae20d2c50709b2148c4e795cb143e06442ba937f1439068626d80ef093e1d2c36b80a30c9222b42d681fb1e4236a410081fd00be104c02885f50b8611440d093d51ecd068624f8f211b52008c3e481a50dea3e3ca1495b70e5a2892077c6d70146014432485f50b8611741fc88ad0966017c33080ef0dea1bec1548451222656741e3933f0112023c8e081a10db208da1e3c6490146117425985c30bea1b5c02f86f50df60aa4889845f078e028c3248c94878f117432480a309661b5c02f85f50b861bd437d82a9115a1b62154c4b307f21134220843f180a0f1c154445f88ba192405184b30dae22b402885f50a3e123c22f84510d3e1b645bc8a028db3298c5d946b9955e084a34fc69f26ee14445f5469fa67e47045f5451f89661c2c26dc44d06cd126e67e8f7883431bd42e385c30342341c2b3849309222d7c818851f1f4511762fa86d70b7e0d9c2268021054a565c8c34423833e31fc15340a39836067405186f903d71bfc0cbd3f302e7021c0cf88e50755028e05180db014608c41f980510bea16fc0b993b12ab251a43a9873900421acc1a58b9a82e7028c2fa805107e608c40b98399004216fc0cb84a308a20d2c22386bf0c6d065e05183f302e60e642fa8a030042028c9e3823107e601442df84a308a20d2c2238a6315924a1c9598dd3119e144409d8fd882e70e9c048c091033d028e0ce8085810a021e1fb94930749021660d819d033e49e2028c0a309b64bd4211822b0bea171c04281ed1332079c37a845d00a226340b9808722a60eaa0b9cc0526b60aa2042c0a30846171c24d80a309b64bd4211822b03d61bec0cb869f010a194c1d5809102e502161d283a129b21acc0cf8085021e276234fc423033b306c1b341978bea0fdc0c6949314fa0e9443940a389b64bd421185c70222030405f8367032e028c65f850929b20674337c7250e561c120cec111033e41a48754197884604441b393e90182136c97a85f50b8e170c2888999010e19bc0ce95c3032e142426994d9163919be05f80c116c643aa26dc59127d20b9a24dd53108bb022c01044238bea01941b3802127d21b5c32485bf0966113402f808907ca2ecc36b82a52b2e09da1e3c261124d0f0636b828e872b0f1c22e43918b8616fc26d8d0c86cf0ab46024349a57251dca1743018e120f04acd40f1895e03c2179c83103150b960c8938c85a30154a418e90847f26a48fb420383be1a7a039ca3300e62bb429e853315e20b3c574416f8d0e046c7c1407380e62ba435c866f040612ac561807701e62bbc0108c0506e20bcc0b782e4840712ac1018adb15de108c57887510ca61b5c9d88adf073e2b8c11f863f0b16566a101c07315d214d41b38349095a27241688ae300e62ba447d8af10ea20e441ce8adf15ba0e542558aef0e6630243fd87e7283e0c0481a93b10da22b8424d83d30a5e2b9c2c5849f2b362b9431f8202893722dc5d0896d0bea058a1cacae300de0a8c255942115de1ccc57287430dbd0e4636b8af086cf0b445718371072a38947ef8af0869312b44e48ac300ee0b445718391106e0bce17989c915c61d0c36f82e485a30b442118af085a30b44172c49f15c90b4611a945f158612ac577866f02df08d410f82f700ee035c084877f105a4e7422a8b9515d501ce0b7842315e21d44359807307f2237a039c4ab15de108c57884ad1392127c572864f01ae166c10f86b311fa2b6c24d83f111e22b8c3a182e515861b641b8839d06ce0b4436f8e35112a2b7c3ff807100e617843138167106a07e4a70809b069123c60b786b30ea20fcc46fd3b10e71108e211883789562bba211c83715c6127c57288df0c9e108c33748df89561ccc41bc53b148a2b9a399caef15c60be4337c4ad139105be519816f0cde14ec573442381ae087c211466f8e662bbc0b78a330cde127c57280550c9a12b44e4821f01ae29145718423872a108c3d5c8950ffe1e1c41a95c9020d1cce51984ab0cdd1ae62978ae68cdf551c0b7d55915e1055e0108c04805304cc118873300421eac08b8ac1256e037c070894102ae04ac0148c7d1979055e1f38158805300a441b85a502de055c4a2416f8e66008411887ab022e0394095953101be1ae409c883702de0f4c2d284af0cdd1eae8e58733826608c41f9873300ea057c3d588108e67009441b85a5026608c406f80e101c625844a0812b08221d4c39983a6906f1ae49e38b348e6731f45bf46b9826612b4455873307361ae2399c1330e6607840ac959f11b6141420483a71bae00844368b9a8e6708c4399813311564a1c1cd92f716fd1cce39983a68f5700940abc021026608c41f9815702aa0e9c4b08753022e0b4c20843cfa78e567c97b41b5a7d2573a099c047009608c41e78133073620941a692f502660574118875307360f3c0258047022e033c1f995311582539c95b8011036a10cc3058a4116462cb45618b2707e2166c9de821702ce20dc3d58191031e2ccc59492bb287a31420dac047009e1142099d2f5036a0f3c1f98047009654c41188ac129ce4adc256804b02ba0e9c0238117009e04cc2808b110d734a1c5bf4133808e013c0258013002204cc0918465277617245cd43cf87e6011c1e741b5808e0fcc0da83cfa8d2)))) (q (q (ReplayFast.packedGroup 6 0x192412a80490a361734a9140ef9aae41c2043d53504ae109c04387490c7e12bc25086790956425c077933d0d1e1a34285856b0dfe16442c288bd15ba2eac5d289e9175a086422a80d7091602ec24140ef92d2099437986f50dca1b9c0f68555117a2312051c1ed0145021e04386790c8e12bc00f86490b9a032411b85910ffa1d240e8844303ba012c2b880ef2a6e02842e593ef270a49542578065063a2ec45a38da4888712bc06485910a21074625780c9009a07444e587250b22192432384af003e252462284431f46140c8c44725895e01340e889cb1bf2032400f86490b221d24392893d212e11247b841d1895e032425481450c9216446be874903fa07440eb80ef0b964cec26a850a8e4b12bc064801f21ca39aa258ca5b00e503be257801f096100b60168069111e53dc0774675982e3202337cd1f02c1083e1078725040216b4176c1df2175083e3378087041e1cc41fc83f305da432c292949315610bb66cc82ed05563ab2176c0b5055630046cc80b505561cdc6c082ab031a010c17694d30f7a222c12d466f9a5a19ba176c27912350aae12b83f707e60084a4983a91809095ea4994a3089e012412a82aa810f0fcc12b8087009209541524257a92a19d439284af00920fdc39883f907e61b44a62825705da22ba418d40d00c91e669f48e868e67066426841eb809a57da0b9c1eb183612bc39986fb0f3217d4216936f0e36570c3979395239606740b9850b07e60f9c7d1819f0f8a361c26a47fb833e0ab23ccc1eb0e66472c2884733833a4fcc0f5898518361b7e21183aa83d706740f5825500921bcc37c89690b22306c0cf86df2ab2430485c8271289e4adc0b9470586ba24042e983a9289e4ada36fc6ff27e60eaa0f5c1eb1f4a07ac60d8c0483d71be460d81ea872b1a341ca46d980761a7e1408d908a3f147c14745d38e4e1c7c4b485d28c6f1c7c1ac89308b5f1a14a5245779d9e0a548db456782f213fc77b451b988a1482258c705086f18b47c04071801601c494143cb89fa2a4a13dc291255905fe14c887102fe4aa404040539a7a2694a484009a222014c862906b04f60f2c8d185ed00121edc43c87b3230a112428d91a0801310dc8c984b120d60f2c8d18053218a09ec3e587c303e2463ca5c90ef00124682258c053218a0b2487782c7086e262c8c944378796468c8d0866d00a643142ff906b0bda09ec2359185156e41ac94e9108879741ac02990c5086e46143d987b70f860f2c13d91a109623aec08880452a6e43bc22682c903e2463a258c5ff0f661ee43af87b70f8617cc13d93412a364a2221bc053218a41ac13d844f23423aec22485e70bfe00d402b918f2512363417885268797014c862906b1e820f2c8c2844f1d7603f421b43cb9e82014c862906b04f617cc3d987b90ebe46842ff8d01261a167c8b5853b0796386475d443780ae12c48d04053a34244442b3866d2346014c21b8f4101fa3aec2279185079618da21bd1112342159c33691a300a60be4178866501e610dc06492f527d23ad45c94437886e510c0644567a34241ac2f391110526159c8c288bf0f721d7c6ab918f089a159c2bb91a300a603cc0b1c16306cd159e8d0906b089e3aec29385668aef15dc83591a10b5e463c29391088b5f11242bbc05301e641ac88891a10526179c8c288bf0f721d7c2358d572326463c2cf847908ea3d048ce848f11c24b5c2a9901a80a741ac88891a1052615dc8c2859f09ae16bc34f8ebb01f212c48c780530c1e494c4e984ad17361afca6c84028d3f16bc835911123420a4c60d89d28b5f15dc8c285af1d760a8c31bd16b20d644448d08293117e1ee43af844d1952463a2d7d06b222246841498577230a22fc3dc875f0f7e1dd42cf8db100de0204156819f02c6468c336853b0b5d15de884906b234203e42b3c449231d149e2f3829912664a72291c5e712661e6228dc66d1aae463a1e5cc1b089e019205cc74d0e925472056cb57189202e2013c3f300aa1d3497a8073004e0f2c05684cb0dce1a341aa908b21610f2e013874d07e601541e586310fa20f8c26586e716361ce41608359004624c2013d3f307c6009a1e5c05505be1d341f987c70a360f8c26586e70db60d641e5451ba5ea01cc3a68523286e2cd2056c9d31816015405685670a3649f449b860d1f46148ca8f451b80aa4f2c2938523166902b63a6820703fe104428d8fa2804f015452080ad1fa61f441708b2307e64fcc06d92f50e9a2c9437a802900e604fc378802705922442056c021165201540ab8371015a2cac550863129ba493c3779521046601cc59a83d70aed02b612a804927e618dc118874d0dea0d7428d80ad19e915de59585791e7d159e59b80552a3a1f1c4e98c0b1fa6149c59a874116524bd4039818f0aee1c62293c74d25ee104c11a86f51f46146c1ae80ad815a4372291cb29035612bc323864913a615dc0c789150e321cf42e68b388a3f3d14685932d1fd51366247845088bf36fc5388389070e29ea22ed52d232d110638f88f8878f41cc2359078845f40dc11742a9803e005400e8d7d13190856adf8214846f0f9c9ee41b3a706126431e41a5a60e1c020d0c2792145028e0d9807280a317d4051806500a103be29385230e3e1c9c2b38a1480a303bc36b80a30c9222b424f80510192068426d863f0bea1b5c209874b00be) (ReplayFast.packedGroup 6 0x10f421d84871c6a08441f683dc8cdf13d41a188a50f7e1e4c064955d03563b042c1c18102990f7e01985ed0b5e22920f7c4f5068617b408e8685097a20e444b84be8197112403c861f0196113c73340cb806617b403c861f20160134040803500b2032c0f784d709fe406434285150ede1edc9488ff703c619ba065c0350bda18940118fc7052209ec12780cb0f7a1eec0d581e30fe6221c7fb9619067e0be41ef41ef80f24a2c01985ed0c3e402c02c8cc3010218943c681ab03c63fdc977833f0f6e1ef43dd875b11161fcc44384bf07be586480c83fb263a134c2898583087a10e43008e3504f607bc3b8478d80f200cc2f6861f20160164337c0c901e609ec7e3461f809a19ba03cc08108de00cc23591ff08e63ddc0268e210bda01e4917844f1db20b4c4c792ef067e1ef444584bf0c3e4892128c04d0a0610c42df95c50ac501e6040846b08de47fc80e844f1db2060491784f5010211bc01984731eee3b643c685ed068601e401f82510f7e1e4cb1b814c80f303cc03c915c8f1b0a448ae4033810211bc01990a48edf1d6c41c843908aa12e2019c08108d600cc846472b8b22162458440338066113c73f4033810211cc787804d006619be282820f03be2c4c0b0403381023e5c01981518892424a019c1512156177c2198033214213fc33786870e66419a337d0ab09ea10cc39990fb20ce046c7ae9200806742ac27a8033023a1a140a78f95067641dc03782290a2a492c25e876f107621ec409827911220e448194151806601bc2398f0f009a10c40bc844909ae42848559093045214540a7811d0d0a016492584bd1f2a0d0419d876f1076420c83b887b00f6204c0f1827901e6224421e94bb206617e46a7414f823a00cc0c085150f1a053a040c0811eda11ec90d863f14260544282804f26f2113cacf92210bbe426c76891d725de0cfc3de888b097e2d2c90c44bf89ba35ca0a8c63f01023db4509909b0bda404484d844f1da206040a8444b830213d425f41519c32453a040c081019205448f8847524360bb480881e323ae426c2798cc88103453c0888ed102a247c423a921b05da404407985eb2a120604407877701020a4484d415182a2404484d866f0a064864282921b24421e44704803505a6475c9488bff2c9d054684d866f0f1e1cac90d81ab244200fc26b8343114a1edc3df87bd0eb61e4c4458151029a3dac2d9800b030216dc29a8ed1087a112a395c4ff03c6488490c872b23ad1e3e84d878f0f23113c7684079852201e40058d0e8f1f17b4224920d00b221cc064466f809a10c4227909b0892177c768920d244201644398791243613b433780c9068600d40d5883f0f1d19be31f90110cde22760ee87088f23483402c88730f2240440ef866e8f23483402c887309ea06043c880c890e703cc13d914e8f230d0c0d581e3029a475c3c887bd25dd20fe148914e8d470d0c2f4868509d259a441c88970d451cae08e868509ea0d046bb8897113a20e43c984bd24021454768844b889648322d7c7bd11161efc01f83430d0a20fc2d746c18a0a05722b9cd651c090b962b982e48ac7083c2b146378e9621ca308c72d0c6d0e36213838c8abb18442d286c0838708740e140af815e157235dc72b0d752316a9b88bf895e1c92391c2750b96090c2df8e7304dd02361fb808c8c5718ac39148b7980e0ab216bc3f905ad1f4e3e98f54915f08ac4b842bd821a0af216dccb305b522562e88a98864f0f4c19348738dca282a438d5ab253d20de03980bb13a51dce727856105223c3a398c2170432086c4dd468f874a429c1d5468d833e0e8225bc0551505126e60c94208783042497384b6818700bc061923482c70d0c90340278a36401c013902502c611e477c4163a0463f2c01390250a36401c6958f9b0b3e11ac26b901b15364054097d4b30aa6174409184d329fa04ba013c3c1004e3fac24d8e68804f1a3c7e581630d1a009ca8e8aa10e4b01446d5468f9f363f2c14990228d1b34ac048851b00c9155e9f98aa08a9305cca064537890a10e228dc1d1078239a224dc37120461b5c366818714d507467e5902309363be429b81d10a3514de026816301e657dc6be80c900aa4fa4820449ba046146c07e81d181f23e6a0b1c3c11cd2058c8128fcb09363be48118557201a11e40e8451f80b209ea24dcf9b0936401c1e08e690cca408c293851b8892403224dc163204a11ac80a9527232e058e7cd83c102c639a2245c0430bce0a4c499930282c7408c3328527201a112403784af02c5110e14c8772879b061c14a867287830f047cd9023084e306c1e6902500ca3fac7e5859f09ae1b5c36694590956104c5bc43cd983611e42358ef9046e40521e0c44f200d095e13c8020846f0114afb41d18892401a0e4c48f0c31049e31785532a0a22d401186f91429022612a80492976018c0338f16810f12bc043806501121bfc74c85910de60744323801f0c921d2449f81c90a1a224c4698127063a0f3424d8bb0839302242c586f30dfe021c32384af003e19243a48065127e14040e441d1894212bc032801f08a2337c29b86790c1e532c4a441c99d3219243238749054a25a42a484570a3d0226257808700ca19243238749003e12ac28382ad054a19e404482550782425c0e48049063a47d43479086810f021c25582dd089254d432384af003e)) (q (ReplayFast.packedGroup 6 0x7c465c420f8092016c10082870bfe06341fb83f319220e92104c05b07ee0fcc1d28049040217fc0c687b30f721d7c1438c9080b7350c1008049050e08246b78cd51a721134164894d00b636d2104c04904aa337a100c20f1b960fd439a804904aa08f43e8820f040208241fc83f31b2a35e41648b9317220ebc1eb8dad00e6359469f423d80920fd41fc823d016a527439b8d951af222246d6423d97020632107c20f016a063423b8b810dfe3882107cd9500920fd41fc873719de36b4a548d79059216f45c8400b847a083c600800b067233e2005c0490bfe063439b8c01047a010c44d820f0f6e33e466987c3068e002a129c20f04790846422948e83df224c6b381e10a0d076634994ae83a31b241508d3c82a30154989405780ae06143639319029105363d689e282930a34579411f81e212ca08dc1d9014e154ca59812f024617442c34119917e155a080c6250ec903761ad917081b31c34367400b855e002c12f40b788f23b9204dc0211cad025e01980dd016e026c08c8129012d02de06e9019009e036204dc09b085e02dc06c851a816f026c040807b006610bc05b80d98a0a501205bc4dd0bda01641e68fe90202544c13c827f07223ea204dc03301ba020402c807b0bda4de405b811901b2146c80c8a49079a3fa404d81018a2a1a143db875b1072224421c84b91f5212142a283551ed2118206cc059023a036205bd379012f020402c807b007608ec01980b70a3640645248685123e145404b84bd1f6620ec3e488130a6d02de2f680b681bb13fc05e40b780b202dc06cc44b2451026ead48fc6810301ec224803308f6036404d808101ba01bc02785e924264de428293492126483c26e81012a264a5413c827f0aee239c1c890d682031a1423d92130f7a222c5ae91d303c252c412d807c8137026c06ec449089e3b3a04dc09b08f600cc27a81810892484c907855309fe424c5848d03023601f206cc449242d026e274811d0302340c0a840818892402a03dc00d1e1d01e69a484ff0862004c00a88ca80db17b4496400d99de00cc224800d1dea013c7be8079065a0ce419f8f3d1e923d4c123812903321aec03d85050a0602042e8844f013613241a48d07040a081c036409b8252091c0918467003605640e9899f06ae1672040c1290d76494481092550aca048c0ac81d3077501ee7be832d1e7a04a4027815e80f311247b280791efa17b4040844f00f6016472740818bda135c2818f730d0a12fc44b889f10721f0425e800304a501ee2248f6500f2106411d8ced08a6113cb2c8e4f0b82170c01a83cd04a63d243db87bf0f961d6c3e1877508724ac421e81ef090a16d43008f3d0f92119478f809501361d6415a811f07fe0374148810125bd01e628985151ee6140c99085c32cb100362248f65089e393c02c800d10361ddc3b98184801b17b401984491eca01e42278e4f00b21a5c0c0842708a601ec2db86050c06003421c85130a2a145c7b984d11e7a0cac08d80810fbe0c2c1a987e9105611f427787732919020601f87b704a500362248f650c0a113c72780590302114c24284350ce609e414883ff001a1edc4528f7c801b1f2478f84491eca181478c85b70bf216d43e58839056a003404a846508c617042e885450862130400880151ee609d492e931c80f7060402c803f083217b46768cf11abe10f424285130a2a145c3e48f731e3e134433986271e7a0a44195811b04a6557c3db87bf01ae026c3c987af0432052203cc03308923d942f68ced19e2135c7be8343114a1edc3de87bb0f961d6c445888700f23dcc27f8f771ed616cc2dc85b70d061a0436586c50c8a3d24799866910ea20d40408d5f087601ec727408188a6121496793e10f92036415a8f1e80f7016c01082a31e3101e62f685ae80670204235847300f63d7c03c80330bda053477a8505009e4de422784491efa170c7278f65006a01641e68f4903a21edc3e181ef1e7a1a1c282804f1c9e00d40e887bd1116567c4558f531ee613745ae41ef82524944686834507de1b4c78c41d18bda4a441298f53065a0784a588f3c829b113c2248e4f1eca060402c87730ce5032e0c08a4080f70204235807b240e0204235807b00f200cc06590030686053476484f503a206ac0f191cd25de1efc3c9858283a30204235803300f201ec065814d20060d0c0c680c90ff6131c592414da00613d40889003029a1a1434391f923021cac064414d807e05340f18cd12399053608880c881970204235807b031a01e401981df1626224c2f6818d03be2c4ca50850123f21a1426b8ec9006a131c12787bd11162d7416991cc80ff00fc671948d00fe1efa062c51503dd01ee03c80330bda01ec718844f1dbe0314224921700b22fc433940c58302074428281df162648e203dc44f019613d40198343007e01e422483df114a1efc3de87930eea222c12d80c501e605340c087b100f50316040803300f2032c22483df018a13d41a188a50f7e1e4c3de888b0eea096c1088181029908463d8814d052206120a6ced51d6e13fc39940c5914a1eec44387bd111613d42f6861f009a18943378b5d2c3216dc341868104420d0c45287bd111613d42d986c50d961fcc3df87750f261edc3ad803f0f6205340d580c5014a0f741088cbb196e109443043dd9bf637dc87a92770ca24bb2108c67300f6) (q (ReplayFast.packedGroup 6 0x231403281ab0096370401383370d2e01c40bf45578aaa33ec6ae80a71c6e113c02688c5198a366c6bf8e33006a216440e963e8aab35742368deb089e11246628e031c6614deb0e94b48a63166c2ca84ab09422f72295c5970b2a2fca053cd5d014e33ec2988536814f029c6cd42b78b36166415b40a78a6237ac2358e13014e17b4148852b1c06123c96b84751c56154c4798e1e8a8b0a441274531814e00d42f68e33053214c43db824e8a6338cc2cd875b1ada112470140a7998a029c67d85310a6f11e46f54531814e33ec71984491c06366c9b187b70eb652d2053c0a7089e37aa053c0450222007c213846b1c26029c4ba84751c5623fcb1a811b1ba2009c70f879d09ce1edc41c93988a57010c2cd85990522016412794bf0871146e3ee894a8a2f41bc23c907889df476c04a44e986262a4418a44e5844a5762271c3dd0fe913869d8823c89b7064448343dd895a0b9a0f2c3dd2a41022e115808b02220792268cc1b08cd0a2e60d8422800b2e5c5e5823101c60a0c002828b0462038ca348021022e1d4c20882cd259613262088e152b86130615782c8851708c407194690042045c3a98411059a4b2c00882c921910a0e14180470096045a002cbcb000a4bd4a75400581c608c460d811701b64fcc3a683e325ea46e401380e3022e1f141a582cd08460e9c382865f247a0d1411e95c300aa013409d8fb71f7a1a1c00241718d661984962843f0e1605c41459664814712fc051412fa2aa04bc7e184e1004d12fe02a927d1d2112e63848d370e010ec61d89017004d048682c8121004e0cae195800882430cb4090412fa2aa138c27d915a8017002c097448b80161a3206ec00b01b9046e005811a890f002c58941278016049a016c00b00590a0e005828288cf002c3fd42038016080a230c00b12ed112e00585668877002c35c41b3801606ca21ac00b0de10e5600583948787002c1e1442f801618f2054c00b0151109600592028837002c872431980160c620f2c00b03c910660058662881b002c79643ff801624aa1fcc00b1e2d0fde005917e87eb002c51643f3801615521f7c00b145d0f7e0058c248623002c18843dd801622ba1ebc00b20610f36005852a8777002c319424b8016092a1d7c00b12910d4e0058fa28693002c81543478016404a185c00b12150b7600590ea85a7002c87842c9801642c215ac00b22e10abe0058b6080d3002c03442ab8016181a150c00b144d0a760058a208517002c2ad428780162802140c00b13a909fe00589c284bf002c4d6425d801626aa12dc00b29cd094e005881080eb002c03a423d80161ce2109c00b042507ae19c802682f3089417c864f01ae1eac400414f92ae4e8a04fc56f00c9025e16f87490db61f449b540918016306c34640898e8e002c35980910da901b64f58e66801b0034019916300da01940d0406d801a00cc8b1914f033e09e4227894f00da3f1c86f82dd20522cfc2388f331bf2158c1ad893c80db00340199163089e253c8a7819f04f201b43b9847122ba022400889010016569450040898272113c75385f5086205e44b5844909ae455c0a7914480db04e4829844f1d4e00d420d823b009a503446284d70892439c3fe8d7d0192451404f923d035601648868f09121900368298089227208f48b1844f00da025c814847b03d6003204bc449228a01e48ab80c522c901b682980892272113c753823d22c611248a28fc71496094c8ae807911c2455c04b84dd221a0cb403694c284a7022489c804f047a458c829847b2bee003211ec0892272067c227894f001618bc9b795a5094219ec6d484612c0e006c372863c811309e4010808922c6109c032894e8113414c0cf827908f211d4799915d0112029c47085bb1f8e15142a991570d464592108c4f109e6009a107c3452571067e13c80210699046645f80c881f353249439310812b3fdc7c581191cba00d44d193030f721d7c3df87750f6e1d6c7c581191cba00d44d180951ff217b407c8fed0892014c7f7411981f2113c7f640f99f163eec7fb80f91cba02547fc866d091611347f740f99f163eec148800b012a3fe44798ca508f211d42358ff309ae3bac7fa812f1fe1025607c8ff7033e046426d800b033e04647f086cd1f760a7402a8fef08a2306ca95966b01921ff411b80952a0237a47d893e9261e3fc4259862905fe27b412e89391f41067e22784491fee3fbc72e80270d8e4f5c7c540f99dd6083c72e8fbb01fa067c4bd84491fde3fdc07c8f8a833f3bac1078e5d00623eec07e80250c5e3fdc14f819f0bea11242d08fef095e12ac2e6935313f214c44fe419f841e39747dd8ff7053e3bac7f684771fea009c0cf8f8a841f3bac227844d1fda04644bd8ff71fde014401e8fe10c5e17f432586cd0cca369c728419f80163fb4652897b09ae13940938ff28233002c0328c1b033e04647dd420180a2192a0f8c40d00e5063632d956e80ff0d0c03f405b8a2a0842005c2ab0015012639889cd134d002e024820100b607c46c1828b0016063401e82010092016c0f88d83051634cc98187b90ebe3402104c6c70db107c602d8049040217fc0c685e507ee0fcc6998043050233a202dc05b016a094a02dc3f907ea016c68d818d294e188a02dc04904aa0fdc1f9805b03e20a9c1d041f18402012414382091a620b2410788790f86) (ReplayFast.packedGroup 6 0x385ca4884491be50296022844f013201c43db80a51962386c6a692ef1a2e3722052c8790f6e0114227804d013201c4281812b086211242ef85c3264249740528119009638bc6ff86c7053234f208cc045009a140c21885df089201c46aa8d450d8e07440a48d3d1a7634bc13c8250814b32ec655962709da432c65a404ba5de506c6e692511946367a022c071008a012cb2380a5009704640228099024e0fbc08d815f08ea012c2348e0e8097012cafb415f808a049c1f781190236012c04c8e2708d657dc703411b808a049c08d80710872026469184751a51049e08c8045014e165c2ca8cdd1bbe049c42e96370af9049e0538cdd0132379c0228ddf08de376408c85970b2a057c2be81ab11b2049a0afc0710132379c0228ddf08de37640538cdd0236046442f87c1024e23640ee846c824f1d6c04c8de7008a377c2378dd90236166c2cb8595056e3754247851118de18dc636411b823201140538099023633746f38ddf194e11bc11b8dd8823701c4278811b0232011404c815f1c4e32d40938d2308d6381c44e88d8824f01140388041089a37d40938e2282bf026403884751ab2010c22d411b808a0fba08cc0450232046c0af809902fd057e0538c1b192504661768045014e026408c8cdd1a2a044c086804b00ea057c12992a32b7111b66e28d40823311b403884f1006e01c408c84751c4511b601b809900e2389c27b845b823238ba0bfc11102fd0fbe053809919ee11d467542ed827201142cd859515361444131c4ad094631ba0bfccb508ea330208dc0a719ba0444653404580e2165c2cc859504c601140bf82ed1a2a13d408d8111194e06041f78aad1572130c55943ef8b36165c2538aa50afe2a8a08dc11b0192098a176c17f2196098a0bfc263008a05fc1768d1482ff01c4022817f1bba58bc41c88970d0a0fbc6b58de287df011403883431a81046e9f485970b2a16245f94045808a098c176811b006e010464b411b80e213c408c95071016212c1f78c9700e213c402081191975011613180450236077c24381588237046c03884f1089a3464b138d26823701c427882630222007c0228099027201049bd81191c5e385c2358e0b023625d2131c0a704c6337221cc4fd0b321654b198c8884c7029c66580a700e2010c278811919e107262cd85990392205c13185371bf5098e2cc85950d8e52d429f96291be507262cc85950ec6212cb17853f0d8e385a053c0a7013201c40e48de70892113c6ff8e2f198252d42f186c70eb621e469e82991ab1072605380710b3616640e482631bc6113c6fd8cbb00b210e440b8763109611cc70583ef08b6135c26e84ed2cb2385c9a48e2288b758bc70b807908f6388a1f7c5990b2a349cb2d854084c711246f141c9814e01c40e4844904c613d426e84ed1a2a37746ef83ef08e637621f7c48f2cae1a84b1842638392112403880a70d8e166c2cb85990b2a14fc423883908e658bc6ec8ddd091e11ec6ef855317b5072603880a70d8e16642ca81c91baa098c29f8847107211ccb178def1be601e423d8df484c701c426e84ed1be637d403c84731bdd072636385e90b321654a5a85fd102e1d6c42588790a7e11cc30e84d709ea137427682790392113c60d8d151bbe0fbc99541c988a2072414c8cb10c42325a0e4cd491aa201e46a640a780e200f40e4809908f238ba052c4f100e1026603880a5013212a41318531014e019466b85990b2a0144392864b199e13c4365862f0a7e339c42392752c7d098e131862f0a620802131c071013212a4236803d08ee381c37f8dc704c6541c40787c111423522131c071013213c425441c989e2046204cc5f5014a01c42cd859508920264267862f26de0724332867b094212ac6cb8943234e098a04cc4490b36165c2cc85950a5633846fd80990d8e155429f8847109249d444c845b0b721a722aac4d709ea151c68c452b889e166c2cc852b296a14de21c8059197514ae2fa8817102a1d6c425882110f258fc2958d7b0c6207246cb452b8bfa178c2fa85990b2a1b1c29f861709ae13d433285471b563412267c5990b2a382c6f786c7296a205c425853f09ae13d42a38d1c895301c42cd8de30d8e12a4256849f00ca1b5c5f044a98b2a12a403286d717f512a62cd859509462be41678c76894b19e438d41198b32165408c41c980aa166c2cc85950c96199433d882903921b941a48bd9094a2fb20e4c59b0b2e16545ed84a517e505fe26e8ddc824f541c94d94b482332a34a8340a5814a029e2cd8595095a128c5ee40a5814e029408c81270c324e0c06492f51d21049e06485970b2a1e6208cc0c927d214ac0a28589095257dc11b8d931b1201940258c9f1b2e560c1168118814f12ac25780c90942029a08ccb3d1a69029e2cd85970b2a18640a28c74814b01c405388bf014a37e4b3588c51b12327c69a8d970096342427e83431679029e45f80a51bf20194b3580c90a620ab4b054071814e38dc6ae80711c2638cc08c8cc5089a113c60d8e031bd6019411b8dc119f61b342678d9a823338cc0388e131aba029c71b82990232380c0e4844919f637ac65288f308ee135c70f81271c55046671985371ab901c6719855519f601c4662844d2cd6380c6bf94b5103e58fa038cd5d00e235fcb1f961b104501c66ae82990aae37ac2f9855519f6029c71b88bf0232))))) (q (q (q (ReplayFast.packedGroup 6 0xf940f086fd03b60a9436b826114fa0b6c038c121051d017606380a7014201d4038808d013a4bd402e94db01ca07fc2fd82e281cb079c2fd95b080bb031c02e80a1011a0dc401292f527d215ac2c485910dfa076c25985a32226112480d95cb1295031e050807125ea0e94012805d1d220f9404693e9018e04ec959835906ae14941d983470622126425940c780e24bd41d2808d27d232843f0859124ba1442053c0a107ca01c404692f527d21bec37a80a70e5a10d4063813b074a1afc3f040c7814201741f28071013a009497a840b0bf63a42053c0a1004a0d4cad2806480bb0284038802525ea01743248647014e19e41a940a7803e2d6a02ec0a107ca02341b8809d004a4bd49f4919700aa536c32c865b0ad616242c887e30a3604ec02e8a2b2a6902860638071004a017c03a808d03da1be43798071004a4bd43248647003e19e48de405d80ba56fa03ac0e507ca0404959810b014e078c999807500e2023401293e90142107c25992b3041a125c2948a8a814302846fc4101821602840128df9011a043c07281e3014e027413c81ab0201043e0858075004a4bd49f48faf1d21042e072807500e2023404e802525ea4fa41e683a502ee0d5c26286a8820335d410a40e5814e031e38495b900e2023497a93e9074a328445e872b10a9029e03a8071004a031c05380e18df6017a063c071004a01d445640a7804a01d40538509053a168403240a780e2009497a86f503ae029c11e80651bf2479c12f40a780ea55940534075813a009403a8087106102a603a809d010e50340128d7d0e924bd42848f1d0b8a3e9c38387890db62b6405493850fba29d203ac74908ba566433e407180ea009400f919525ea009403a80711d22031c6d585f500c9031e0128ed680e301d404693e9018e164437f8070818f01d40128065004a01d4a6c809d0d621fdc99e93e9011a1d1caac839d0a120f94150813b118e1acc97a837126de051407084d50a16031a070d36f055207fc70040c18dce2aea03ad3e929b201d4999408d81824fa4072809d0182023408582a325ea07841d294db232e113c0f094db008e04043e9815512f2009400f84610ae20f9493f92f503de03845f18c4b057e062c0a285d11c21042ea6c81019eea1102046c0c1011a19fc0608297011b030404693e901cb56e417340e185be0382046c0c103c2536c8cb81c703a649fc04e802525ea4fa415382af01ca013c15383a51e3649040468e91051e45f4162847b0966124c238915081cb078478d80e19d22069a060c09d004a4fa4053804f0a8e021c0aa956526de4102053c02500c902760ab92f524f1024674283aa811733d430682751e964372038c0ad0f350096048808b004a01c408680bf018208ac97a870924fe0f3404e94db021a0444211848b0dbe0d5c49290c10e8e4d343728376813b01c4088809d1809029601f816e813b01c408884668123022c0b9807081170094038810d045612bc97a82830336022ca06872f07ea22fc257809100aa4e8c54d87d681174bd403880bf018204340128709079a08ac141808b111e4fa44ca4091827656fc5d3408b8b8e091c04c8431027656fc4ac4025a7d24bd4038811103c6077c2c880c1004a02fc08683f9111e249411581cd0116122c22094751515022e0868111095e22fc379809d207a1cbc098848b117a0a14aea93a311820ab43b6816506f2042c5a44071a7d201c403ac59105cd01c611593e918365484a9880e101be079c038857105cd01c660d822b2a62079c0388621158212bc9f485cf0baa171c2ec8241266614944b34071a5ea4fa403a80710b1216440f0808b2a42048c07180e5012212bc41987d7056214e461b40918ad612bc45f872f0df21bcc581809d24aa08f43f1831d08460b2c048408b80ea01c40f080250b220084087808a80e34bd4052809900ea12bc9f48c1b2a42038c07080df056230dc2b88070814b306ca90822b01ca2b2203ac075226a306ca98409985de05b203ac4af25ea16242c88c1b2a4254c4071812316d220cc61b876d0fae050c47540718a721f5a02ec72b266d012e59a8bf905ea2f42022c5e5085100b607d85a90479002e02280a70016332c016844f192500b6053800b19e20a64053800b008a33c4038809919ee17a422486c719c234f493882b68017011404c80710b360134016804b09ae113c21884490bbe5904b21965b024e1b1c27a8d291a4233fc68c800b047600d414c8e8d0bfa016468e86990201012e022804b005a01c4b13805d00ea112468c4075808a11240388db3109e1f04a4d96271a890176038804b2c4e046c022844f1955012e01680451a4e11246fd804b089e32ea025c5990b2a06040a582b6805b0114227802d09ae140c08c80a5196100b60258113021a01d4022804d00ba10c46158203094612b42e080bf038a2be4232802c8233057c025804500e2166c2ca8db3108e1d6c41c962f0232140c131415f809603cc022809900e238bc6cb85e9089237ec28f8d5480970114227804b00e2046c093c4b509ba072208dc44900890296038804519761374b1384491955012e022844f014a1d6c224804b2c8a32ea025c045014a1d6c08c8503009a10c42e1932124ba112404c8071056e37fc6fd812b0b321654a5a8d450d8e012c3df884d0a7e13b48658df48233011422785991962) (ReplayFast.packedGroup 6 0xaf4126923b2b86020c0f44099812e0084602805505c212bc33b8aa105aa044c04c824d13360d6c2454099812e12bc33b8aa10576055404c85f70b99025e05c951d13da026402a867d0c8e19240b688e304da1af404b416d82da0e8c0ab416daa3a026408c416580a209120aac8bf154104668ca8ed280db09e4010806d0699022e3438043121d01b6036827900421d4c0d0840702ca055404587290592130400895c3256e0632045c15504f21d4c03681a1080e05b40b2802101164dac2598825059a038c08c823c81174ec404584c1077e43720aac2790ea601b40d0840702aa16b401284cb0dee2e541ef82c882db059492983e3176505960128c8e82ab1a4487b84c080db019c3a9827908224d940ff806d033e055405688db27aa09d48f7872282ab067c0368753082208c497b81552ab219f4259827924a62ecc4f48b9f14ae2e344af8bae82ab09e40cf806d0ea6022e36895592762022a04fc33f065101b63a9841103f609e40cf806d04e209bc2e4801b003a0b041e4406d84f2067c3a9841103f6308c0368275003a0f249558931263d01b60cf87530dce25a2033c75304f20084033819f048601b402a8c5d15fe494c4a7809f082207ec0ff82310f8e4e0c5d9863b12fa05542ee8391066105560cf827924a6015435883190661027e9298055080e0f8c5d98271056a174c2e48207041501b625080678ea601b4118841102ca0e6c13c8021033e20940aa806300ce0f34a27406d84f200841a682790ea6027c0b2839b02da12cc11a93c725ee1f1c00f802102de571486d827504260c44008801d11b601542d8806d077e4dc42bf83de82df16fc2e4911682db09e44a8936b04e2067a01ec03d006e010c71d416584f20084a86415f82be04045a2415f9ce253ec72a406d935e01b20aac2c9059a09ba0a5d261175d046639385d312020044264409f84f20084a86839b029609e481e80550e5e067c13890db0232027a0a5c4af003e01942fa85d6828b0dcc52c4131810e21c2097c8b104aa0db2093c96d050d046e2158d52823322fc9d14115825236ea03fc5e3053201fa02bc32f06860cec02b806f09ea3bfc7808efb16863c2c342811d00b63c1c96c827908ce3bf42248f0500ca26243368f1080b717f402d4057851a015a01fc6c7007e0d0c671876b0f7a16dc4458d6a82230094a32410f9dc63e642398f9082170f1c8374101866e07aa072d24120d9031e4778e64818328fc51b8389146902a601280c8814f25a413940a580d2182a005c00b0f5d028600581f8813b002c3b3408d8efa265203ac5212a4501c603891f3209101c6021803f1f79018608a83270d563e1202ec2ab08a10096038805d013a009400f92f500c216242c8807503c2023474880550fba1d246e7845d0c92191c37985470692321c5858a7d0e2d023605080610b2202345d340a180c201d40f0805d0535023604693e912462eb2046c08d00c201d42b5805d25ea4fa405080a5251a2eb45d18b590fb2295a052d28724a10286046806100ea164403885d10dc21adc34a80a127de359c16040a1a50e50aa046c06100ea07542c885890ad601c402e809d004a007c095872b28860ab43f18047130e0a0203ac0610b221624038805d013a009497a80751d22023437f86f30df21cbc9688ba701421cac26684d3251a007455382a481432a1c99b408d811a01c401292f500ea3a4402e822c811b018404681db039e009403892f500ea3a4402e809d09f251d41c586b104ba0a92046c075004a017403892f51d224b44220947509f101d602e8071004a4bd403a8ab5168e2a0a03ac05d0e92018437f834f15050186038805d013a009400f8075011a02843a482a5055a018405291f5096e106a052c0a903d9028603a805d004a01c497a8e911505023603a807100ba009497a93e90e12536c05083e5232e3a44116808d014a4acc7fd40a580ba01d4012807125ea536c8cb8e91045a04bc2858ba6811b01c404e870907ca01740468caf0549023603a805d004a01c497a94db232e3a4411680a1035629f488e9123208a3ee487f85f109f6029203ac08d24fe009403892f500ea3a44053844f034d029e04e805d05590236038807500ba0274053808d0df6071c0e986f5054a0b4c1c580c106a6014438d40c1855e009400f93e90d7e0d9410980e90359023603a805d004a0232053c02528a601d6038805d013a4fa403a87490cfa021c6e782a5055a425c030844d04ee2a9c2e5860d0dca251a03ac67929b501c6038802527d20632038c075014e01c4438807500ba029c0388749018202746e78025003e4fa40438fd304ca0ebc54540c18dce52da053c07500ba0274a088261266614241f28fd280e301d402e80a700e202863a381a480e3029c05083e500ba01d404e802525ea4fa453e807103ba2daca258bb3096501c697a8a7d01420f9403a802500e20c4c18a80230552174449a407180ba4fa403840a7804a4fa425987252705028602e8075004a1c24046c50928ea017a03ac5910b1200949f480750e921d1c2599113087e029a03ac025013a01d49f4818d0b22017400f808d0de602846e786490c8e0d2454540a7a7d22a2a050c6d700bd0236012809d00ea4fa40c6858900ba4bd4220870301825044ad584b328ea4e0c88994e515b2112453e877a80eb017404e92f527d2)) (q (ReplayFast.packedGroup 6 0x390c24e949700f213b44b24031890a04c401e8003006200ec7418e7f089212840708e771d0249bc40b876308e639e40e48e7b00f205aa0e4c68509ba145425e416b9d0211ec73e403d807a331c73a80311e0904c636b849b00420e7c60d844f09423a4455e411ba46a0e342278039a23e3c1401c8f8c81cf196c32b8659264a4c2a05cc1c7000a01541d284c504c207cc35f80e705be08f431c80b88187564c534405f838e001402f942109661074a9a806480bf071c002805f00ca0b9c04380e080bf071c02f800500aa465c1308025074a536422086b307d23ad415d82d70bee10ac4ca405f804a071c002805507f60e7c1cc874d00be2574150813118322f9c14780c3019235d4163800504f2046c91a8f951b7a072432e411b804a001413c93d502ba135c3f2816b034a281c84740c3800a0e7c1cc813100aa017c989828f038e00945f38c1904ca1d344ae82a107f64d340e7927d01ce4af406186c102360572061c1c7058e001413c80c30399073e02a81c712aa312c70041cd9f2a36f432e891d039303f433682fd0ef104c602f81c72842015498984b280bf1d3402a8e61038e01942fa874d000a4d3402a8265019a08f402f86ff02624cf41228eb4826301942fa8005073e1744345864b000a04c42a383b1277d017e0e3934d000a09941cf805500be0ebc0cd41c7800a01542a181c71832108a0e3c8a700090716268800483670014896407f830213d403f41ad903253020d4c0450d8e4f620d2c0bb00e5066e00280871515065e0ae94eb08ae01320c6c3350666009a016c49f0059062e4db924d05f228f20bfc1c703a6084a0bdc22501ae1c449d94177916607f499d84ad003e162c3a580a32ba6354a0b7ce1d02ba02520a7c7470fc9029e053819e829708f41de827e81db0cf419f802681d300940ae40e18b4218b481e84492b4a4dbc09b80a30296053c2598e010e16081c07480ed272a37e4070816f000a00940cf883716a63cc20b7d5a5207a1684316844926de1c2c076953501c3427c070842e829f052c2d0862d0baa1cbc39295a5089e01440b7814f084605b42e9835327e505be0a585a10e5e1c949b78051026e028c251862d0baa5694227814f2a6a067c002816d27e60f8c3a68029112a152409d9531272a2d320b6d1070755052e2278366826f04dc60d86ff0df2065c0ce8137814622b4028872529b21ad435986d7004a192c31784a50de61cbc37c86ff0966007c0328e0121be112c18b82071eae10b409b40a38c7e12b400f816d00ca17d425580250e4a127c25285a1207a10dc3a5823d0296028c37f90df115a162c22592f70c561ad427482d9149e13ba051c01f207a17d421b874b047a4f1c2d681fb03fe028c3c588c306c20fca051c0c90bea10c42a3801501461844461416d89561b5c2568413004a1d2c0648367115a16b40ff80510e4a113c25f815584ce192a0a5c6b3115a1afc396806526de1c940a184b31c02052ca9a8d8682971c9c38f80630365050e9e383a4821312bc00f81188207089c1e0409d81aa04249c393e0809b3e2404e8e5b020601347f141039fd23ee404e8e5b053e08e401340e3855a001205cc3c50585013602685e71fd102767dc809d089e3f8a04ec00504f23e2404bcc15194901362248fe508863fa2025c4212cd90016025800500ce025c9e780550ea6013204bc04b000a019c0108c0507362c9c592809716520c0c520816706e21d4c02a823525ee16b41e98b9516664afc3f887e706a21a9c1a34097809600140338097166a0f8c97b409780960014033875300aa16949e7804d8d661382002c04d0cca00141748021180a012c9f9804d00aa012c05c95cd000a025cb048b38812f0134ae6800505d62e6429e8b9c800b012c02a841325ee001404e8097017302e42a14097800a013404b82f7136502e69d180e314a60e9a04ed5cd0099001605c8005009a025c33284ad1dd21f3434d95bc800b013404b82eb0cca012c1fd809d017200143e640b9948a012a04ec4d70172027401340b98042025c02592f708261d5c026866500aa050c1d395bd0296129c2a192b727460b341e1409d879e012a04bc04b167208d4520853b18c9013604b804d09562cda04bc04d00962cdc3aa80972bea4f3a04bc04d166a53b4026c04b009a0f8c0258067009a025c5fe92f72b11025e025806700aa025c74c83a70352132a04cc3a71809025e1f1804a809b01340128072809b01340d580c9009a025c255804b00ce270402580670942548ca2c81c3004202742bc809913fa29ac5f080bb00ee035c72681030b0a1dfc1358bf6813b063c1f681c30356299c7a389f917ba01dc06b81030efe1e0404e87a102ce05ec5dc81bb2776111204cc18f0e7a14f44d9871907b2295a04bca69009a27ec025806700ee27ec3e3804b00aa026493e82e3189656b420992f714a62bfc5ef80d7012d026602580cf2b5a025e5e2818f25ee0f4c4fd82190176040c3c087a12a8651fa026c4af06d612bc534804b00ce575a025c021180a0eac04b8021180a0dc4257867705c22a8416a8155009a1bbca908ac1046601cc02580990af21124041874727621c0c1e98f3f252d026604b8021180a0b849ad850e809b025c0108c0505c212bc33b8aa100aa0264a6e85c90b82174431c95c5009a43049ba404d85ba044c02684490f9e) (q (ReplayFast.packedGroup 6 0x1942fa80870862023c15387490942191c0098465002a0044b2c84af003e0e7c1cc84ab089219e449884cb260201d402f826524fa04ec1d782071fba0fdc7ab88c680eb09dc55391f50c1a1b94379878900e905be1cf803c824f056c09380050cf219940108065089205bc005915d20a23a94293914282df00840698005033e05bc0b9c1d5074d05be1ae8355022200941a9882f0ac2027cb0841278cf61bcc324864701a6007c2528127176905964b1902882b7038403241518dce12320a3c1c3061a2742093c6490c8e049a09ccf291e6639044c48f36807b017c01e40c796d6060c0c380c6824b035c327810282430f9c9ee8b36823b15ac1e9934a820f03dc019406581a6019207bc66d003100be856844f24624824083802f01ed041e904923101ee135c64c922a81ef167c8b340f38bda5552069c19d010a4fcc25780850462306c21180050dfe034c08b84a301c2157a069c6ff0dd60214257872f004a306c211800502e615243e290bb2786563c09d8c3d15f62d3c2bc90288123108c04840d18f8a0c2a065c17f11b501ee03d8f7a817329a406580b91005032e0658a6901a21e8c5e940d181a606ac06889fb034a032c1b88be914d202e45f780190a662fe424f92f9278e2f7c1e9856b0afe035c26d8bf481a312b406840cb97d2034406588ed13f5032e06981ab00320694522849f17a62f7c06b84e50e7e032c5fe40d381a602e484c40d380e6034c5fe858d01a303445fc40d3936a02e653480d327d22ebc05c80d3859e56b205cc17702ba01cc09f84ad003227ec06481a51dc9006602a800501a22fe400c80d3175e03cc1cc8a6917a603dc5f786bf004a07443a5823d01721b9c74883e911da05ba07bca6901a614d45fe40f381a22fe420980f301a62ff400c800501ee26d2079c4ad1d21034e0688bf9000a00641ce8fde803303445fc93e900324bdc5e980d314d22ebc0e8816f0b162612069c0d117f2006497b83a501a500660688bf927d201cc5dd800500322f4c18283e314d22ff45d78bc5076e214a00cc3d301a22fe49f480730e96034c1b8805507f6086c5d783e90dce08f400c856b0b1616045f48bf5028e06f43cf87a110a21fe42008c2d0e1a2ff41728eb0803303445fc83fb01a60e9402a874b047a1ac4357959b2bce4e4c02881ff00323a42069ca6901a22fe4069817717de14d436b8bfc81a703445fc841317a62eec1bd802500e62fa40a0804d002e4dcc0ad812517d214ec84c84bb17f9034653485a52b5a14cc1678bee819f00942bc8072801f04840a8833902c9002e012800f166a033c2ba857b01a229345ba8217095629140bb84ad170e2d945be849f13be0be41f5816916de02ec06b8ec5035e002a068c0a30c6d033e007856b15aa28c4563849f095a4f1c2558acd138e2b2c56b838702f1032e9d881c6801f15ac2d2857915a62e14372800f2b362e0a007c6e511ee003c25786470e9219240028837019212942e68c87074e1cec792400f9462003c372853315a2130c2b28daf09463d6a007cad70c7e28c44e38005106e4bac1838acd158a2d442618b3f087e51dc13e4007800e2cd4520858521b1001e0398b35043a15ac5998191000e274c52084af166e1a2443287a1001e2c94a1a83d327e5003e0028b2b070a2d62003c59301e601cc5998191166a0874002856b106e0324003870d0e261d1439e874116562ce459b800f1152215c42d87850f52041406581ba801f0644002845308aa2cb462e8b2715fe003c00581671481003e06780d524ce2c8a003cb3509ae03cc5998191043a244c48b80050ad64a3c2d3886710c62194434884310a2209c3c28107020a51b406781f701a603540688007165a2c8c33081d908a61c2c09c848303b60474007880f082e19c42508b3683b710cc0ed41398866114c2b5813903b7153c38a8519087e2cc209cc63f0272244c48b811d094201bc7008c3308fd076610e85a710ca209c431885103224a3c26b854d08fa120408e85eb23f9075eabb829f05263a020e9c8ef03a5075603683a083a739347068eda812b05744db809513de27a40e8c3db00e5071e2c580a32b35027e04f92468187071c06141cf873a0e2a06ec20501b906360c68c8c80730e3401c41cd806a15120e3c1c7186d072611f823c82d71a2c21d414b92620d8c0a5416586460cec7c34151804e00241908120827b06944fe41339ef601ec4bf413183221c62095c02507d103ae51f83871619016e5f18506802f001402382ad0846016c0238005055a005c347803185fe04f4748853d01d5005e0238005054e0ab4074805b00aa005c00987f702325364748860d00be00c42c581650601038e02f8e9080b7016c02380e280b7013c099805b00ca054202dc05b00be08d497b812b00b64f1c02f405b80b608d497b93c7025722ccacf405b800a0e7c099803d86363a54ad64031a4fa07fc0da402f99b6401427a9208800704c401880031e2600d47294003806204c401e816b006a00bc785868524ca00d400184dd00b6498a017c11b0262127c01e802f025655649d884a101c2072403c959a83931284251904082d704c408d84850062393c01e80030d861b5caac816b1c961124723926f0fd607220b5c03d089204ac71d85f11c9e00f4242802f1c8e49bc40b875b111621e44668d3d1c7a116412481d9130e) (ReplayFast.packedGroup 6 0x7450b40bf803a286a05ac01d0965007e00e801e815f254c05c817918d62a8a04dca1d0136032c4de405780ba12bcad5919708ba4a7c32c80a9080e015cacf8505015d015e02e874928fa12bc00f80570956112436894590856407c32a40af9166047a02bc0a900ba1d241a7947d004a044425784ab01e202bc368935914c207c465082211c823cdc02b8ee4815f03c4257802104f24d640f890ae815301748cb86592b564a7c3a4834f28fa00940888367089e2a0c9ea824b1065029e02e95ab014d026602e947c8127007406440918126469400891e1012202642278ec1012202d404991a5002247848f185e901020164841912d01fa09ea052c05d01c1024e0d9809301fd026623c91cc8127113c8e680891ea6026402e844f239a024c09b91dc813311e48f0409388ee02467a98089803a02a2043c05d232d02161088ca480d302ec9fe405d80ba00840088dcf0146021a02ec011180a0044156403f8be203ca014c029201213d4908402989be1374013401d807e00a40e2801d01a612b4012805d0e8e12e42b58069269622ec0e78b5480d30f4c0a88f4e807f007460d803f011201a40e284ad18362a24533403f804a42ec0e280d3007e4ce400e808481130244245408383a22eb2034c029038a033c5ac405d8052071400e84ad004a4bec06088f503a20a3a014c01d095a2f4400e8a5d003a00a429e8bd5003a14cc5e686b301124b1a014ce85110a007606d8029003a00fc2568c1b08a24fcc02e88b7074e0f8c84e952280bb102460d803f08a2128c1188075021a0b3402e80690696111c1f183dd0a1a147426180d080d34d3411881cb00d202fca3381e5262101d601290ba805301d401f8c1b256e020c2288367116e00a2041c08301b608c460d811701be2b04a98825b01a600fc8e48423000a20cc6a581a6810708c460d811701be2b04a98825b256e034c01f80831866118c0498cdf018e154c07c40938462306c08b80df158254c412d846300ea007401f84ad0846318c2014083983600fc22840758106067c0d08279003a0e9c1ad84a301a600fc2568c1b095e0014abc84c708d6024c23a807502c9024e09f80328107067c13c803f18364adc830401dabd651a411892cb183600fc2289253033e00a42518753095a1b446c386af0c16029400e8093128900fe60d84670106128c06980990dae55649d882cf2182566c7a78005124202bc036905522ce458c01f8fc8815f0f4c2b5800506e212b425780af166e291c0a98b5916e1026604c8b390106034c057cc1b02690266041844901a612b460d86c328aa0e9ca14813516fd020e2568083013213449664099810612b436b828b059e4f3a041c19f089202bc04c808303fa556436b82791836090c06e8175041a2b040f2824c813302bc92e827918360262057c4ad2a4612b44ca86d706e24ec4aac827901a612b405780052182566c036856b14ce2d6452e40af84f2001436b83712762556405784a301a6306c8608f4f29b2566c0a786a70ad614141148113028e14cc5ac806d1799051e25684af01722f745f98bc30cd6199c51d411387c605b2057c14705260a6460d81a1105e02bc0898c1b08923a7c3ca815b1d45044e13c811282b712b460d8a8b0a060df43f04113a4ba0e9a057d559015e051c1498c1b053220bc2248e9f0f2a3a8c0cf82792b6a3a8427f84730ac20434089923b25160f5c2df8b7a815f051c1498c1b053220bc2248e9f0f2a3a8c363819f034209e425187c9015e01e49d1924308f6158408980dd05b9051e13c8449094606840cf80330f92051caac93a30ba653620a3c1a104f212b4ad7413fa09a0a64750413583ae518a07dc0fb0ab2118c45a81230426006c01181c8825f00cc7d5412d855a2ce2093cf291ebe19b47b0410596d6034c5b582b90c5e007c0938df100a2028c08286e50c9617342528ec70cf60d240cd412796d60ae431784a10401041600f862f222a001402885cd0146192c043c08728b1040e10880f481d705bc0024067a036143403340d597162c92060ca6d01820e3c07540cb8a5a2712050c5171e01026e297853b1451023e32880d5020501d6259855905b9018e03180ca80cf01d40128067147201d40128a61028e27cc033808f02ba026c09f949881372984050839f0a66026c5b940a1809a298462e8533189a0dd461c408f82ba298405c8b15187a04fc082804d254a0dd45bb8c4f076a2e5c33a8651025e30f40ae8b1514c204fc082804d254a2ddc1ba8c4f076a2e5c06a83f118f205a43ea80a1031e15a46294067804a05744f9807514c2019c58a8c3d027e041402692a5011e2dda082c13f073e026c5bb406793e601d45308025028e1d4c05c8105024e2414567806700ee04b45cb8171161e4b0c3bf882d29c210cca7f8082825b1d4c3be839f07362b3c4948b00824f04144f9802502ba29844828b2f004202e4033807701363a6c0d8812c820b27cc01283e3024e023c0828ace824f2f0405c874107a6063c38c410584f21d4c3be839b03a9026e033809a80eb29849f4841306e20e7c1cd800503e227cc03a8bcf165e2edc08281670311026e03b809a8233089c207408f873e598a03ad4d514c1019e03384e280cb10942b94015826a09fa008c0250022056c09380650bea021c218808f054e12bc00f8679023248ca008c15b024e)))) (q (q (ReplayFast.packedGroup 6 0x11e40448f36810f08b482b801123da022402ed165031e113c4174049801602d2021c09f117200de1928008806300dc89d8031089e3aa201bd16720aa010c0188ea909e200dc85e802104f2458c2ff81a8806f13c482a80311d5230648908a43193500c6018916720aa458c363844927ae451a018d13b20aa17cc0188fc92a12203c3e090550be600dc0379579049d00c68b3913b20aa32242788805101e202c403875b0f82212c3af80751e6a20cc0d388a1225e0784024803122b1012628081648063458c00586c7029259b485e9147171e123c2898e590169002e05480a500161c843aa809c8017029404c80ab047a12ac22480bb0062001405483710092022402e8665010e002c8a68121000d02ee2558657013200c40cf86a52ab2548a055c05d0062001402480891065029e1e981ae809312840244087800a002caba40498062021c0248c04810f0094018805d0f920014229866501920eac1d0874f0d6a0eec232801b01564e1404380a7029a2cb40ad80bb16550326018800508a605fc32d80e72616021c9ea819f00e600c4002808902b60acc520409d80620eac3a7809c817707440bd409da5d20eaa043ca57171a2e9407c80d5043e0272011c01b004602ac1af821280b330540004049804200c6088819b0092017433280bb0062021c02c8ea90892451c293905480b303240438031009201642fe926b009217f42248473227d016602485e10192021c01880bb04f2199430d844910f222043ad877500b209e42f0861b11061f04ad18473209901667208f2b2cda016479781850c423b92064c0870176112425082a701a612ac05280c902ce25a4985801b04ee427cacb40c9810e02ec22484a1054e12ac04c874f28b2548c92e94510359021e05d866501ae021c32c930b004a004c45a80c900460584018827902724d540b240d78062017441940d381760ab2064c74900ba1f9205dc44f021212ac05d80f128b102ee01884a1021201bc2558099004a032403980bb2a2207f49a740bb88be4bec07f80bb027e1d143f740c980ba4ce205dcbc901c22f4406b87ef0e7a04345ea405782ca1fb477840498222009425080c900ba015c3e480490546113c09692b50061015e13c805d0066062c0978f7b08920694854921500b200fc9564049833612843e4807308a612ac064805d0cca015c02480bb1ef6393c03d8f1f1ebe189c01b8808817701cc0a380bb026e037406987450af250b49f0405781be015c09a40df9e6600c602a810902fe00c2064c2ad04f2017401284ab0126113c0a080c91ebe3c3c7578ca511e63bd426b96551ee503260d2813701e614f429980df120603220a0cc8b238a4e6c019412da2c644e4019847927363cca067c021010500060678083222a41bc8d88293014646cc3368d71236211348d485fd1aae148c43c888310fe21f4026875b0f82222c44395a326063d0c000843d0a2a46b486591af236a13b46c5869c82330d0c02640cf889e020e4a78ebd1d7e1b5c363812c80d3028c111405f8af202ec08c87188093017c1fd81ab09ae03cc02483d30129017e1fd806905f202e4255810900be00c2034c37100d2020c25580b8810706ac0d2857b02f21d0c40084e50ffe127c0fa87a72806297a034c3710bb606ac1fd8a6701060126039857b00920dc406780b90e9205d403483fd0a761ffc3d3852f02fa04f40d2963b019101a6039857b01c204d40be87a50f0a01a42508bc8819f0124067852f179a0b3c29d8bd4819f01cc0a0857b00220dc461a87ff0a721e9c0be81bd034a04dc31b80ce82ef390477e8f331e6e01fc772410d8dae0224008810d004a06c460c8003284205dc0d286c31dfa3ccc34f8f148363043404486d70022127c25084d901c620ca086c0252762556436b808929b2004499982cf0e8e042405a81c70c6e16ac0ae83ff01f6406c0868832835f028c33f419d8e8206720d1c1d117a506865a080da80d30864034408f85e2023a032c0650819052636381488337017420e417f80ba4c4a0bac05d069d059e02e867c82ab00bc77040a580ba56aa051c0a300a301740d18167004a024c0ba80a500a205520bac02501260294008805d0346059c08280730032068413c819b09ae014405a87250c964e0c317817f02ea2ea42bc86cb1e05068e00886d68343004436b8005190600440d0419da51e04660fa81188337004436b9458831f415c79b91672b4600ec23c87b70f7e1ee489e875b0eea1d7c224844f2292014c755418b8612113c09740af815e026a0c4cf9501ee197200ec01d17cd061e00e957c81ab007406a4067803a019a075c01d01d500f600e803c81c700740714095803a02520c1c01d200105fe00e8fd4816700740594177803a0b420bac01d063500c600e8030827b007409e4171803a1ba20b7c01d2c2105b600e818a82d300740d14167803a22b2006c01d0019059600e81f082b7007441b4049803a01220a6c01d0299007e00f8c2882a700742ae4147803a070a09fc01d171104de00e8f46826b0074692409b803a026a08fc01d1d21045e00e8760822700745bc410d803a572a07fc01d1191033600f80cc81f300744f440f3803a26ca070c01d13dd037e00e89fc81bb00744f340db803a2812069c01d13e1034600e8a18819f00744fb40cb803a2822064c01d13e9031e00e89b88183) (q (ReplayFast.packedGroup 6 0x6bc535802908a6153423e84e7004500a62d280490e1610fc9f140238c82190c0c894d710c6214443388a30ada1d042358041085215442a688050dba4bfc3da802b0682184c06c401f81e60694a6b88650f4253443a081910ada4a3c41380930b4a01442418481084e114c00d833d211d006e005828f003601cc5d680f90172007c9ab88650f420dfc5d38051029e06bc5d583d302de534200dc023174606ac00d40238046007e2b5801e804702e407c828f175a029c9dc401f80a2088c147401b835e0f9c03940158002020a009d6392101002e00a85ab036a002c36b80a927d2065c209800b8016028c05493e90026023c04980a329d623aa009c00b0052127c00a85810b5615ac054874b27d21bdc0448033007600b42ac87c908c6048c0b580130036008c1ca901b003e1afc04b403381461224475812f0d8e0162005c49f002a028c2c080a927d2113c02b80330112019c1cc83e309d20a9c00681ad001603440b788771edd019e054844f00521a3c05f800c80671124054802901464fa404792f7074a50a422780a3012602540d28067017600ca033c10f013606946b1807b1dde110c71c402980ce00a402bc005001900a600a80890152019c08d84490b021d2caac963907fe16ac24f80fb0d864fa413c805714a200a4051803f049e1ee43af8d3d1491015ea75805680cf02a400a85810e965564b1c83ff011216ac24f80fb01464fa403388eb017620ca04bc0b9176e2f5c5f58bc1032a2f92047c01500761104016401581461c240518069278e025c047874b093e00540a183ab0dc609a4130835d016617dc0664097a7d2023c049844f278e088c347809f01a5005603493c7011e1d2c24f80a915520dc41d285ad03fa4ccc38094db06de1b9c00a82f3076202ba047c74b0e021b9c209812a80b3152c5d8404d814601bc12c815480030134047806f0002095c04b404d814209e40378001011e01340208059014641e42f58429100e1d7c8229077089a19b407740a180de033a047c02100de000402c8279194a01bc000808f0146109c050810b08ea064c83a408f80b201bc00080a320f2008413c8ca480b301bc00084270146016427884eb238e1c5c8e1806f0002432c23c8f4c803f007c1e8407f80fe031c0478a6e81bf1b0c1c183970f05035e0b1900281ab024c0694055804a0152069c00d034d002e0058188815f002c05740678016019a068c00b020d03260058b36818b002c07140c3801603da00cc00b003102e600580b8817f002c0b840bb801605b205ac00b02d102ce00584188157002c689409f8016047a04ec00b022d02660058a788117002c0684087801631a203fc00b151d01e60058c2080c3002c60e405d80162a7a01dc00b092222d42c080b4806700cc279800d1e5100ce2b090af001b026403080890066003477e808924b200ec2278e4080773cdc14c807f006a3b940278505280a11241628e8d1e5500ce0308089001a178423980330076017414c929d0f6e1efc3de87b90eb61dd4445875f00a6021c03c84492282452434284dd0d39021e224913e80bb11cc030805d010e113c03c8ea080bb017422784491d3d0176044800d0bc218fc3ca805c810f113c751403388e60184044800d0066415c3048449209500ce03c904c801b3ccc829800d2b461edc41c8061010200cc03c915722ca031426e8fc72986013c282940522190186044806108923cac31f8133089e390492c93d71df9018623d915d08920184363844f24ad01961a1808680c33cdc23d9160802f009400b80ad00ab000c0ae4017802e029497b81511741005e3ae8017031900f63ec8144801f11e416240038152003c00180a50dae002c012801702b202d4a91843f1fcd000e00780a9004a024c01e809d09ae015403487470a02141436b800b0d860144018871d106602d445a800300ca0184936808b221d018682490570bde413a02ac00b01520094049805500c2003c028803d013a242404f92590156459405c8615031d02ae00580250d8e26fc0948073017212c409b861122ba06dc3268346813f024c26b813d163e3cdc7978f310d0a14144b98f2880ab00940498055013e267409e409f9e6e0ce477e405581263c946d2813c801f02a401e809f000a0154052800f150e0a9428889d70dfa052a052c00b0149027e05580a900a200c40128093013e142a055c00b015202d42428087045a04ec0128093007a027426b86fd0156113c224896b02ee0df48898a0d0d8e35b409e875b10da1fdc329883d195a067a055c0a9004a024c04e850d00c257d46fe40a9804a1d2c2c580a3278e12e2052c0eb01c50186008803100c2027c28181a6813f027404f896f08f6223204fcdfd033210fc024406180160274012850100c237f40c192b880c3021c4b78f090d8e04f201ec025035e028c38483690ad6061c04f803d014a02a44ae85012566018201ec00b007902a600580a30e12061c2b5844106d206bc01280a525e607f405a95032a45029605480a52262074409a40a99e6e3c9c19f8efc814b002c09e8f371e4e0d040d181d1092a2c340ce80be813f028c1b481af2c420a6c00580c3022614f4059409d8b0a1b9404e878b00a21c2204ec0a30c6e053c04e84c32a450276372858528ee159409581fb0e9a4b2400887e48133028c0184087845a021c89e80110062) (ReplayFast.packedGroup 6 0x6c0078013004a0242009c0890022004c007801b04f235d40048cc7049e1efc40680170e1e00640138c892b21009e00b9181065a481a009c0890036004400780130033005c37640138026248400d800f002e21bc00d8019065a11ec7be4019802e01f479e40138112006c008800f003217b400b802b1e12004c07e851f0101006600b81be8027005c511400f8026003c97b801b002e0294021400f8026004400c808907f6179c00d8279002e0024663800f260611443dd88b70fb60b1c17e82fb0cda256c07e88e88033004c00c8921278e00e2009c0130022006c00b8043004a030c8ba832d23c9004e04480270022006c0078009054e009c228860f00d6027c05280131e35003e00b800f0061009e04480090022006c013832d005a3aac0618154805b006c013832d0032179c0048443005a11248a440278032004413c8009005e009c016c09f014a3c6c490802c805f005c0048c2e804f4a743dc875f0f7e1dd43db875b006a005c2f380531081006600c801a803f060400f40198022022400b80190cba009c196807d1dcd00ae00b80090f2d009600b833f006d005e00b8009180a00ac00bc017005e0024156802525ee00e6052800c804b005c00482ad22f60a9c204840707c60b6a00bc017007200941d0402b804a012200bc02f00120ab4008802b0172006c00b80910076013c0019404807702b43369084805700ec044802a807700bc00482ad054e0d540278129022a011c82e80e480570024156801b054e0d540088279246a00ac3db87cb025601441d6803b006201947d68d5b1dc901461dc88dc809b19b4064404982e6001a023d2510b9650ac13b830f00c500be0178055003500961aa802480730024602402f811200bc01c808504f2001400d80110062019405b4039805e00446ba801b00722db40e687bf0eea0a4406b80b9024e19b4971903e8073002472f83431d9900be01780a30012021401c815f052208b2017c02f003500e60048ccd0d5a1efc01c84d7101a0a540828047017a370a023c8eb0796122201cc4d703a602c405e8e62805f040408c9172801300e4004801b063a010c00880170122030c017832d22e900ee00580a4807300e402394050006006a01cc0090036095c076844f045e369c652401986860caa004c44f04ae00e40238009194a135cacf858e8013028c00c8039007601246ba8c1900a2022400d8257009a3214004832d1ec6481ca89866d18ad002600486c72301014600d89b1005d013600d8051065a3d8c90386d921a9012600d803100ea003e007926c807700e412b803b194a135c074403b8072472c00c801b00de005418f80a307a900e600c801b04ae00ea00cc0590032011ca02803918324f1402b81e100b602d201cc01902524a8c023940500b201bc00a80a31aea006c19c825709ae32947b195130f721d7c02692068033095c042808900b2028c12b8039009235d412787b70f961d6c3e18c1900ba006405181270cda113486891e9280222448798be323f1017605190d3089a47ac44886d3041e47ea024c0590146006c12b806f002a0cdc8028eed0bda544c3dc875f200601246b040598036095c0378059008e501426b8ca5227a0ce400a8c1900ea42dc8ec82091e51016600d80a3006217b412b8071049e1efc406807116da4d642144057808e234ca0281e107c227fa028d1811e761b6486140498d9a400a01dc103194a03d2012c19f000f0094003800b2599001e005800700d100a601d8029172500ee005925b035e00ec1e980a3017201249dc856b044501260248b970a7203ca024c3d3014602e43a183fb0016088c36b856b0b220dc400d8153186a1ffc43592f114ee036c0dc8af4805300a401dc00b173100a601d8029164601061cf86d680774b045ce402984f200a401d80410016307a020c2790076010403c8a7b00ee0014144802515ed010601d80cb04f200a201dc03b04f20104079800b0a7a0682020c03b007f01dc00f403b8d8609e4020803b0c2a002c5079323007e0e9c00a4041807618540058279000a010429e80f3024a29ca020ca7701b62464608403f84f2037c1cb838100fd00ee00580990a7a0182014c029164600ce036839b02ad00a600580b9000a00a406e8225007606bc1e993a90ffe00cc0d783d3004a001406e8af5132215ac034403b804a00a40288b23000a0e4c01d8af516b215ac06a403b805203741128743000a2c8c1c984050ffe1e1c91b81a11f9d00ce2d28051035e0474111402da78e00443a89471097100ae01f824e80530384014802500560014005802d017201440198b07029e2c1429c8a3680671d040d783d300bd00b601481af004a0f4c01580b900e61d04098402b80162f42014c02900162cac5ea8615005a00cc01d80f3013a2a5c0158e2880772cac005802917aa00b429e803381822a7448c8c54805b2f540058b2b005a030455f8a9d00ee14d400a8c6126460ea2016cedd17a900ae2bc8025146d00a6043808b165602ac02e807707560052011c8d714b9007e05c801f0016299a00fc0250b4a014407981a50092007c0398a65082a15e44c98a5510ca1e840118a6b0052123ca91945928a21614999402380e61694028814f035e0f4ca7581c0803f01cc07994d710ca209c3d0886310a206942b694e30e82064494794d107a6007c46a88d114aa))) (q (ReplayFast.packedGroup 3 0x643b48016801f008c0088009003600c42f082790d860e74016844f089200a400b804b001e4ae4310813a805b004401880090bc200bc016802580ea11e4012402d805e0024015807109e60114403875f1a7a005c2268027803e00a2011c0a300021b5c22b4015807a008a000c0150002009c016803529e60ab40264037858e027a004c00920a500d60049076805f0024824402d801241e2015c0091f0900a60048e6c804f0024822402580123bf200cc009204d005e004904a80270984014400fa09e002600780070036004c00b800905220a4c38740138026003c0034013802e002431a882f065a006a007c009055a) (q (ReplayFast.packedGroup 2 0xfc00280288003000401980068007003400d800328b100360208000801300041cf87530036000c0464001803601540008005004200a400f802a80030024000800b01890006004803700360a94009801501460002004c00d00460044018802f004a00bc011800f074a0d14004802b09e6009c13c82a3089a) (ReplayFast.packedGroup 0 0x16000c00e80090001000e0018021000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35600 : (runProg 6 (evenMask 217) (s35600,get4 s35600 0) p35600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h116 h122 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7133,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4802,Z7764,(R u79 Z745 79)⟩,⟨Z1629,(R Z5419 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2606 49),(R Z6598 u122 122),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3799,(R Z7244 u82 82),(R Z166 u36 36)⟩,⟨Z974,(R (R Z4972 u76 76) u90 90),Z974,Z974⟩,⟨(R (R u38 Z1948 38) u40 40),Z5847,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2914 49),(R Z6762 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z370,Z4140,(R Z7490 u88 88),Z370⟩,⟨Z1235,Z5120,Z1235,Z1235⟩,⟨Z2169,Z6106,Z2169,Z2169⟩,⟨(R u126 (R Z3224 u122 122) 126),(R Z6905 u82 82),(R u126 (R Z3224 u122 122) 126),(R u126 (R Z3224 u122 122) 126)⟩⟩,⟨⟨(R u44 Z580 44),Z4548,(R Z7594 u116 116),(R u44 Z580 44)⟩,⟨Z1403,Z5300,Z1403,Z1403⟩,⟨(R u126 Z2377 126),(R Z6350 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3393,(R Z7037 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7170 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4886,(R (R Z7816 u116 116) u122 122),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6690 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R Z7280 u82 82) u116 116),(R u65 Z221 65)⟩,⟨Z990,(R Z5010 u76 76),Z990,Z990⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5978,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2989,(R Z6798 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z426 1),Z4242,(R Z7510 u88 88),(R u1 Z426 1)⟩,⟨Z1291,Z5188,Z1291,Z1291⟩,⟨(R Z2236 u108 108),Z6147,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3250 127),Z6944,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4704,(R (R Z7631 u116 116) u122 122),(R u79 Z657 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5328 u22 22) u86 86) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6409,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R (R Z7201 u82 82) u122 122),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1798 100),(R Z5573 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2756 38),(R Z6717 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z284,Z4018,Z7321,Z284⟩,⟨(R Z1072 u86 86),(R Z5054 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,Z6023,Z2109,Z2109⟩,⟨Z3068,(R Z6836 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z472,(R (R Z4296 u22 22) u86 86),(R Z7533 u88 88),Z472⟩,⟨Z1307,Z5218,Z1307,Z1307⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6195 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3272 63),(R Z6970 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,(R Z4747 u76 76),Z7683,Z696⟩,⟨Z1482,(R (R Z5356 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6491 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z7087 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7219 u82 82),(R u65 Z117 65)⟩,⟨Z948,(R (R (R Z4945 u22 22) u76 76) u86 86),Z948,Z948⟩,⟨(R Z1918 u102 102),Z5739,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6740,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4092 u76 76),(R Z7395 u116 116),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R Z5076 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,Z6067,Z2142,Z2142⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6883 u122 122),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4438,(R (R Z7563 u88 88) u122 122),(R Z510 u90 90)⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨Z3323,Z6999,Z3323,Z3323⟩⟩,⟨⟨Z716,Z4780,(R Z7730 u116 116),Z716⟩,⟨Z1529,(R (R Z5395 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R Z6558 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3560,Z7107,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7139,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4811,(R Z7768 u122 122),(R u79 Z749 79)⟩,⟨Z1645,(R Z5428 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2633 113),(R Z6618 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3817,(R Z7249 u82 82),(R u100 Z177 100)⟩,⟨Z978,(R (R Z4977 u76 76) u90 90),Z978,Z978⟩,⟨(R Z1998 u40 40),Z5858,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),Z6768,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z378 u40 40),Z4166,(R Z7495 u88 88),(R Z378 u40 40)⟩,⟨Z1248,Z5144,Z1248,Z1248⟩,⟨(R Z2184 u108 108),(R Z6115 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 (R Z3228 u122 122) 126),(R Z6909 u82 82),(R u126 (R Z3228 u122 122) 126),(R u126 (R Z3228 u122 122) 126)⟩⟩,⟨⟨Z586,Z4636,Z7599,Z586⟩,⟨Z1407,Z5308,Z1407,Z1407⟩,⟨(R u126 Z2384 126),(R Z6363 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3399,(R Z7041 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7175 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4892,(R (R Z7841 u116 116) u122 122),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),(R Z5519 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6698 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R (R Z7290 u82 82) u116 116),(R u65 Z232 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5034 u76 76),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u104 Z2066 104),Z5994,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3024 63),(R Z6804 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4260 u22 22) u86 86) u90 90),(R Z7514 u88 88),(R u65 Z440 65)⟩,⟨Z1295,(R (R Z5196 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2241,Z6163,Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R Z6949 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4716,Z7643,Z669⟩,⟨(R Z1445 u76 76),(R (R (R Z5334 u22 22) u86 86) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u104 Z2494 104),Z6418,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3458,(R Z7065 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R (R Z7205 u82 82) u88 88),(R u65 Z65 65)⟩,⟨Z878,(R Z4930 u76 76),Z878,Z878⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5604,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 Z2790 126),Z6723,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4038,Z7345,(R (R Z297 u86 86) u102 102)⟩,⟨Z1130,Z5060,Z1130,Z1130⟩,⟨Z2115,(R Z6034 u82 82),Z2115,Z2115⟩,⟨Z3086,(R Z6845 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z480,(R (R Z4300 u22 22) u86 86),(R (R Z7538 u88 88) u122 122),Z480⟩,⟨Z1355,(R Z5223 u90 90),Z1355,Z1355⟩,⟨Z2305,(R Z6203 u82 82),Z2305,Z2305⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6979 u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z704,(R (R Z4752 u22 22) u86 86),Z7688,Z704⟩,⟨Z1494,(R (R Z5365 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6511,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,(R Z7093 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7225 u82 82),(R u65 Z129 65)⟩,⟨Z952,(R (R (R Z4949 u22 22) u76 76) u86 86),Z952,Z952⟩,⟨(R u38 Z1929 38),Z5750,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2863,(R Z6747 u122 122),Z2863,Z2863⟩⟩,⟨⟨(R u79 Z341 79),(R Z4104 u76 76),(R (R Z7410 u88 88) u122 122),(R u79 Z341 79)⟩,⟨Z1188,(R (R Z5082 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2146,Z6078,Z2146,Z2146⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4458,Z7567,(R u15 Z519 15)⟩,⟨Z1389,Z5265,Z1389,Z1389⟩,⟨Z2347,(R Z6290 u122 122),Z2347,Z2347⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩,⟨⟨Z720,(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z7738 u116 116),Z720⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5400 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),(R Z6566 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R Z7115 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7149 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z4823 u90 90),(R Z7786 u122 122),(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),Z5484,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2645 u116 116),(R Z6626 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u100 Z186 100),Z3830,(R (R Z7256 u82 82) u122 122),(R u100 Z186 100)⟩,⟨Z982,(R Z4989 u76 76),Z982,Z982⟩,⟨(R u104 Z2006 104),Z5954,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),Z6784,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4184,(R (R Z7500 u88 88) u122 122),(R u104 Z392 104)⟩,⟨Z1280,Z5172,Z1280,Z1280⟩,⟨(R (R Z2188 u108 108) u122 122),Z6122,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3234 63),(R Z6915 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4660,(R Z7609 u116 116),(R u15 Z622 15)⟩,⟨Z1411,(R (R Z5315 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u126 Z2393 126),(R Z6386 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z7045 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7180 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),(R Z4904 u76 76),(R (R Z7852 u116 116) u122 122),(R u79 Z792 79)⟩,⟨(R Z1763 u102 102),(R Z5538 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7307 u88 88),(R u65 Z239 65)⟩,⟨(R Z1044 u22 22),(R Z5040 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2076 104),Z6007,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3049 127),Z6810,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4272 u22 22) u86 86),(R (R Z7521 u88 88) u122 122),(R u65 Z449 65)⟩,⟨Z1299,(R (R Z5202 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u44 Z2248 44),(R Z6174 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3259 127),(R Z6955 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R Z4734 u76 76),(R Z7649 u116 116),Z688⟩,⟨Z1464,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6446 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3464,Z7071,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,(R (R Z7211 u82 82) u88 88),(R Z87 u82 82)⟩,⟨Z888,(R Z4934 u76 76),Z888,Z888⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5660,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z6729,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7359 u116 116),(R u15 Z302 15)⟩,⟨Z1153,Z5067,Z1153,Z1153⟩,⟨Z2133,(R Z6046 u88 88),Z2133,Z2133⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6860 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z484,(R (R Z4308 u22 22) u86 86),(R Z7544 u88 88),Z484⟩,⟨Z1364,(R Z5229 u90 90),Z1364,Z1364⟩,⟨Z2319,(R Z6219 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3296 127),Z6986,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z708,Z4764,Z7697,Z708⟩,⟨Z1499,(R (R Z5369 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6531 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,Z7097,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R Z7229 u82 82),Z146⟩,⟨Z965,(R Z4955 u76 76),Z965,Z965⟩,⟨(R u38 Z1933 38),Z5821,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2882 u40 40),(R Z6752 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z349,(R Z4112 u76 76),Z7436,Z349⟩,⟨Z1192,(R (R Z5086 u22 22) u86 86),Z1192,Z1192⟩,⟨(R u44 Z2150 44),(R Z6091 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3166 127),Z6893,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4482,Z7584,(R u79 Z551 79)⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨(R u38 Z2353 38),Z6310,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3352,(R Z7015 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4791 u22 22) u86 86),(R Z7745 u116 116),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5406 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6578,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3593,Z7120,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7160 u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4856,(R Z7805 u116 116),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5495,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6666,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z201 1),Z3843,(R Z7268 u82 82),(R u1 Z201 1)⟩,⟨Z986,(R Z5005 u76 76),Z986,Z986⟩,⟨(R u104 Z2013 104),(R Z5962 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2975,(R Z6794 u88 88),Z2975,Z2975⟩⟩,⟨⟨Z406,(R (R Z4192 u22 22) u86 86),(R Z7504 u88 88),Z406⟩,⟨(R Z1286 u90 90),Z5176,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2215,Z6135,Z2215,Z2215⟩,⟨(R u63 Z3239 63),(R Z6929 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4680,(R Z7622 u122 122),(R u79 Z646 79)⟩,⟨Z1425,(R (R Z5323 u22 22) u86 86),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6398 u88 88) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R Z7051 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R Z7189 u82 82),(R u1 Z40 1)⟩,⟨Z811,(R Z4914 u76 76),Z811,Z811⟩,⟨(R Z1787 u36 36),(R Z5566 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z6713,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z3976 u76 76),(R Z7312 u88 88),(R u38 Z251 38)⟩,⟨Z1063,(R Z5047 u76 76),Z1063,Z1063⟩,⟨Z2104,(R Z6018 u116 116),Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z6816,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R (R Z4288 u22 22) u86 86),(R (R Z7528 u88 88) u116 116),Z459⟩,⟨Z1303,(R (R Z5206 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u44 Z2255 44),(R Z6186 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3263 127),Z6960,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z692,(R Z4738 u76 76),Z7658,Z692⟩,⟨Z1478,(R (R Z5348 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6478,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z7083 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7215 u82 82),(R u1 Z92 1)⟩,⟨Z934,(R (R (R Z4939 u22 22) u76 76) u86 86),Z934,Z934⟩,⟨(R u38 Z1875 38),Z5733,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4068 u76 76) u90 90),Z7368,(R u15 Z315 15)⟩,⟨Z1171,Z5071,Z1171,Z1171⟩,⟨(R u44 Z2137 44),Z6059,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6878 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4394 u90 90),(R Z7555 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1371,Z5236,Z1371,Z1371⟩,⟨Z2330,(R Z6227 u82 82),Z2330,Z2330⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩,⟨⟨Z712,Z4773,(R Z7711 u122 122),Z712⟩,⟨Z1506,(R (R Z5391 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6539,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3546,Z7103,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3793,(R Z7236 u82 82),Z162⟩,⟨Z970,(R Z4963 u76 76),Z970,Z970⟩,⟨(R u38 Z1943 38),Z5839,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 Z2888 104),(R Z6756 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z359,Z4124,Z7462,Z359⟩,⟨Z1202,(R Z5104 u90 90),Z1202,Z1202⟩,⟨Z2154,(R Z6098 u122 122),Z2154,Z2154⟩,⟨(R u126 Z3217 126),(R Z6900 u122 122),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4530,Z7588,(R Z562 u76 76)⟩,⟨Z1399,Z5295,Z1399,Z1399⟩,⟨(R u38 Z2363 38),(R Z6338 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3375,Z7032,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4795 u22 22) u86 86),(R Z7756 u116 116),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5412 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6590 u116 116),Z2594,Z2594⟩,⟨Z3615,Z7126,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7134 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4806,(R Z7765 u122 122),(R u79 Z746 79)⟩,⟨Z1630,(R Z5420 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2608 49),(R Z6599 u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3800,(R (R Z7245 u82 82) u116 116),(R Z167 u36 36)⟩,⟨Z975,(R (R Z4973 u76 76) u90 90),Z975,Z975⟩,⟨(R (R u38 Z1950 38) u40 40),Z5850,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2917 49),(R (R Z6763 u82 82) u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4158,(R Z7491 u88 88),(R Z375 u40 40)⟩,⟨Z1236,Z5135,Z1236,Z1236⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨(R u126 (R Z3225 u122 122) 126),(R Z6906 u82 82),(R u126 (R Z3225 u122 122) 126),(R u126 (R Z3225 u122 122) 126)⟩⟩,⟨⟨(R u44 Z581 44),Z4622,Z7595,(R u44 Z581 44)⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨Z2378,(R Z6354 u88 88),Z2378,Z2378⟩,⟨Z3394,(R Z7038 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R (R Z7171 u116 116) u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4887,(R Z7817 u122 122),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6691 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R (R Z7282 u82 82) u122 122),(R u65 Z225 65)⟩,⟨Z1004,(R Z5029 u76 76),Z1004,Z1004⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5982,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2990 u62 62),(R Z6800 u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z429,Z4246,(R (R Z7511 u88 88) u122 122),Z429⟩,⟨Z1292,(R (R Z5193 u22 22) u86 86),Z1292,Z1292⟩,⟨(R Z2237 u108 108),Z6155,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3251 127),(R Z6946 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4710,(R Z7632 u122 122),(R u79 Z658 79)⟩,⟨(R Z1442 u90 90),(R (R (R Z5329 u22 22) u86 86) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,Z7058,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R (R Z7202 u82 82) u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4923 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5574 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u38 Z2765 38),Z6718,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R Z294 u86 86),Z4022,Z7322,(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),(R (R Z5057 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2110,(R Z6026 u122 122),Z2110,Z2110⟩,⟨Z3071,Z6840,Z3071,Z3071⟩⟩,⟨⟨Z475,(R (R Z4297 u22 22) u86 86),(R Z7535 u88 88),Z475⟩,⟨Z1308,Z5219,Z1308,Z1308⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6198 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3273 63),Z6972,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R Z4748 u76 76),(R Z7684 u122 122),Z697⟩,⟨Z1490,(R (R Z5359 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6494,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R Z7089 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7221 u82 82),(R u65 Z126 65)⟩,⟨Z949,(R (R (R Z4946 u22 22) u76 76) u86 86),Z949,Z949⟩,⟨(R Z1919 u102 102),Z5740,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z6742,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),(R Z4096 u76 76),(R Z7399 u88 88),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R Z5077 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z6069,Z2143,Z2143⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6884 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4442,(R (R Z7564 u88 88) u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1382,Z5262,Z1382,Z1382⟩,⟨Z2343,Z6246,Z2343,Z2343⟩,⟨Z3324,(R Z7000 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z717,Z4781,(R (R Z7731 u116 116) u122 122),Z717⟩,⟨(R u126 Z1530 126),(R (R Z5397 u22 22) u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2543 49),(R Z6559 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,Z7108,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7142 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4815 u90 90),Z7770,(R u79 Z750 79)⟩,⟨(R Z1653 u88 88),Z5457,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6619 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z179,Z3823,(R Z7253 u82 82),Z179⟩,⟨Z979,(R Z4980 u76 76),Z979,Z979⟩,⟨(R Z2001 u40 40),Z5860,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6776 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z379 u40 40),Z4168,(R Z7497 u88 88),(R Z379 u40 40)⟩,⟨Z1259,Z5145,Z1259,Z1259⟩,⟨(R (R Z2185 u108 108) u122 122),Z6117,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 (R Z3229 u122 122) 126),(R Z6911 u82 82),(R u126 (R Z3229 u122 122) 126),(R u126 (R Z3229 u122 122) 126)⟩⟩,⟨⟨Z618,Z4644,Z7601,Z618⟩,⟨Z1408,Z5310,Z1408,Z1408⟩,⟨(R u126 Z2386 126),(R Z6366 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3403,(R Z7042 u82 82),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7176 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4898,(R Z7842 u122 122),(R u79 Z786 79)⟩,⟨(R u100 Z1752 100),(R Z5525 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6699 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R (R Z7291 u82 82) u116 116) u122 122),(R u65 Z233 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5036 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5995,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3025 63),(R (R Z6805 u88 88) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4262 u22 22) u86 86),(R Z7518 u88 88),(R u65 Z441 65)⟩,⟨Z1296,(R (R Z5197 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u44 Z2243 44),(R Z6166 u122 122),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3256 127),(R Z6950 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4722,Z7644,Z671⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5335 u22 22) u86 86) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u104 Z2495 104),Z6426,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3460,(R Z7067 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R (R Z7206 u82 82) u88 88),(R u65 Z66 65)⟩,⟨(R Z885 u22 22),(R Z4931 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1848 100),Z5606,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6725,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4044,(R Z7350 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1132,Z5062,Z1132,Z1132⟩,⟨Z2121,(R Z6035 u82 82),Z2121,Z2121⟩,⟨(R u44 Z3087 44),Z6846,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z481,(R (R Z4302 u22 22) u86 86),(R Z7540 u88 88),Z481⟩,⟨Z1356,(R Z5224 u90 90),Z1356,Z1356⟩,⟨Z2315,(R Z6210 u82 82),Z2315,Z2315⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6980,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z705,(R Z4754 u90 90),Z7691,Z705⟩,⟨Z1495,(R (R Z5366 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R Z6522 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R (R Z7094 u88 88) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R (R Z7226 u82 82) u122 122),(R u65 Z130 65)⟩,⟨Z960,(R (R (R Z4950 u22 22) u76 76) u86 86),Z960,Z960⟩,⟨(R u38 Z1930 38),Z5817,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2870,(R Z6748 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),(R Z4106 u76 76),Z7412,(R u79 Z343 79)⟩,⟨Z1189,(R (R Z5083 u22 22) u86 86),Z1189,Z1189⟩,⟨(R u44 Z2147 44),Z6087,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),Z6890,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4462,(R Z7577 u122 122),(R u15 Z525 15)⟩,⟨Z1390,Z5266,Z1390,Z1390⟩,⟨Z2348,(R Z6294 u88 88),Z2348,Z2348⟩,⟨Z3335,Z7012,Z3335,Z3335⟩⟩,⟨⟨Z721,(R (R Z4786 u22 22) u86 86),Z7739,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5401 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6567 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R Z7117 u122 122),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7150,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4836,(R Z7791 u116 116),(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),Z5488,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2652,(R Z6627 u122 122),Z2652,Z2652⟩⟩,⟨⟨(R Z188 u76 76),Z3831,(R (R Z7262 u82 82) u116 116),(R Z188 u76 76)⟩,⟨Z983,(R Z4996 u76 76),Z983,Z983⟩,⟨(R u104 Z2007 104),Z5955,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z6790 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4189 u22 22) u86 86),(R Z7501 u88 88),(R u104 Z394 104)⟩,⟨(R Z1282 u90 90),Z5173,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u63 Z3236 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4664,(R Z7611 u122 122),(R u15 Z630 15)⟩,⟨Z1412,(R (R Z5316 u22 22) u86 86),Z1412,Z1412⟩,⟨(R Z2396 u102 102),(R Z6387 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3418,(R Z7047 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7185 u82 82) u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,(R Z5539 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z6707 u116 116) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3883,(R Z7308 u88 88),Z244⟩,⟨(R Z1045 u22 22),(R Z5043 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6014,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3050 127),Z6812,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4282 u22 22) u86 86),(R Z7522 u88 88),(R u65 Z450 65)⟩,⟨Z1300,(R (R Z5203 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u44 Z2249 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3260 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R (R (R Z4735 u22 22) u76 76) u86 86),Z7650,Z689⟩,⟨Z1465,(R (R Z5341 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6454,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7079 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R (R Z7212 u82 82) u88 88) u116 116),Z88⟩,⟨(R Z889 u22 22),(R Z4935 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6730 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7360,(R u15 Z305 15)⟩,⟨Z1154,Z5068,Z1154,Z1154⟩,⟨Z2134,Z6050,Z2134,Z2134⟩,⟨(R (R Z3119 u116 116) u122 122),Z6861,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z485,Z4344,(R (R Z7545 u88 88) u122 122),Z485⟩,⟨Z1366,(R Z5230 u90 90),Z1366,Z1366⟩,⟨Z2326,(R (R Z6222 u82 82) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3297 127),(R Z6989 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z709,(R (R Z4768 u22 22) u86 86),(R Z7702 u116 116),Z709⟩,⟨Z1500,(R (R Z5370 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6534,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,Z7098,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z152,Z3767,(R Z7230 u82 82),Z152⟩,⟨Z966,(R Z4958 u76 76),Z966,Z966⟩,⟨(R u38 Z1934 38),Z5824,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2883 u40 40),(R Z6753 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z353,(R Z4114 u76 76),(R Z7450 u116 116),Z353⟩,⟨Z1199,(R Z5088 u90 90),Z1199,Z1199⟩,⟨(R u44 Z2151 44),Z6093,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3211 126),Z6895,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4490,(R Z7585 u116 116),(R u79 Z555 79)⟩,⟨Z1395,Z5292,Z1395,Z1395⟩,⟨Z2355,Z6314,Z2355,Z2355⟩,⟨Z3355,(R Z7024 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4792 u22 22) u86 86),Z7746,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5408 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z6579,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3602,Z7122,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7162 u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4857,(R Z7812 u116 116),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6667,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,(R (R Z7269 u82 82) u116 116),(R u1 Z211 1)⟩,⟨Z987,(R Z5006 u76 76),Z987,Z987⟩,⟨Z2019,Z5970,Z2019,Z2019⟩,⟨Z2981,(R Z6795 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),(R Z4198 u90 90),(R Z7506 u88 88),(R u1 Z414 1)⟩,⟨Z1287,Z5180,Z1287,Z1287⟩,⟨Z2229,Z6138,Z2229,Z2229⟩,⟨(R u63 Z3247 63),Z6930,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4682,(R Z7627 u116 116),(R u79 Z647 79)⟩,⟨Z1427,(R (R Z5324 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6399 u88 88) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3436,(R (R Z7052 u82 82) u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R Z7191 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4917 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5567 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6714 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z3986 u22 22) u86 86),(R (R Z7317 u88 88) u116 116),(R u38 Z262 38)⟩,⟨Z1064,(R Z5049 u76 76),Z1064,Z1064⟩,⟨Z2105,(R Z6019 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z6817 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,(R (R Z4290 u22 22) u86 86),(R Z7529 u88 88),Z460⟩,⟨Z1304,(R Z5208 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2258 44),(R Z6187 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3269 63),Z6961,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z7663,Z693⟩,⟨Z1479,(R (R Z5349 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2522 49),(R Z6482 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3491,(R Z7084 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R Z7216 u82 82),(R u1 Z104 1)⟩,⟨Z935,(R (R (R Z4940 u22 22) u76 76) u86 86),Z935,Z935⟩,⟨Z1897,Z5734,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4072 u76 76),Z7371,(R u15 Z318 15)⟩,⟨Z1174,(R (R Z5073 u22 22) u86 86),Z1174,Z1174⟩,⟨(R u44 Z2138 44),Z6062,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6879,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4396 u90 90),(R (R Z7556 u88 88) u122 122),(R Z507 u76 76)⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨Z2338,(R (R Z6230 u82 82) u122 122),Z2338,Z2338⟩,⟨Z3318,Z6995,Z3318,Z3318⟩⟩,⟨⟨Z713,Z4777,(R Z7722 u122 122),Z713⟩,⟨Z1512,(R (R Z5392 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2539 113),Z6546,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3547,(R Z7104 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,(R (R Z7237 u82 82) u122 122),(R Z163 u36 36)⟩,⟨Z971,(R Z4964 u76 76),Z971,Z971⟩,⟨(R u38 Z1944 38),Z5840,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 Z2899 104),(R Z6758 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z364,(R (R Z4126 u22 22) u86 86),(R Z7486 u116 116),Z364⟩,⟨(R Z1203 u22 22),(R Z5108 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2155,(R Z6099 u122 122),Z2155,Z2155⟩,⟨(R u126 Z3218 126),(R Z6901 u82 82),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u44 Z569 44),Z4538,Z7589,(R u44 Z569 44)⟩,⟨Z1400,Z5296,Z1400,Z1400⟩,⟨(R u38 Z2366 38),(R Z6339 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3378,(R Z7034 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4796 u22 22) u86 86),Z7757,(R u79 Z742 79)⟩,⟨Z1606,(R (R Z5413 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z6591 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3616,(R Z7127 u122 122),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7135,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4809,(R Z7766 u116 116),(R u79 Z747 79)⟩,⟨Z1631,(R Z5424 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2610 49),Z6606,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z173,Z3810,(R Z7246 u82 82),Z173⟩,⟨Z976,(R (R Z4975 u76 76) u90 90),Z976,Z976⟩,⟨Z1977,Z5855,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6765 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z376 u40 40),Z4162,(R Z7492 u88 88),(R Z376 u40 40)⟩,⟨Z1239,Z5141,Z1239,Z1239⟩,⟨Z2180,Z6111,Z2180,Z2180⟩,⟨(R u126 (R Z3226 u122 122) 126),(R Z6907 u82 82),(R u126 (R Z3226 u122 122) 126),(R u126 (R Z3226 u122 122) 126)⟩⟩,⟨⟨(R u44 Z583 44),Z4624,(R Z7596 u122 122),(R u44 Z583 44)⟩,⟨Z1405,Z5303,Z1405,Z1405⟩,⟨(R u126 Z2380 126),(R Z6359 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3395,(R (R Z7039 u82 82) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7172 u122 122),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4890,(R Z7837 u116 116),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6694,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R (R Z7287 u82 82) u116 116),(R u65 Z226 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5031 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2064 104),Z5990,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u62 62),(R Z6802 u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4254 u22 22) u86 86),(R Z7512 u88 88),(R u65 Z434 65)⟩,⟨Z1293,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1293,Z1293⟩,⟨(R Z2238 u108 108),(R Z6158 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3252 127),(R Z6947 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4712,(R Z7640 u116 116),(R u79 Z659 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5332 u22 22) u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨Z3455,Z7060,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R (R Z7203 u82 82) u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5577 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2775 u22 22) u62 62),Z6721,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4024,(R Z7331 u122 122),(R Z295 u102 102)⟩,⟨Z1075,Z5058,Z1075,Z1075⟩,⟨Z2112,(R Z6027 u122 122),Z2112,Z2112⟩,⟨(R u44 Z3083 44),Z6842,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z476,(R (R Z4298 u22 22) u86 86),(R (R Z7536 u88 88) u116 116),Z476⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨Z2295,(R Z6199 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3274 63),Z6974,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,(R Z4749 u76 76),(R Z7685 u116 116),Z702⟩,⟨Z1491,(R (R Z5360 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6495,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7091 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7223 u82 82),(R u65 Z127 65)⟩,⟨Z950,(R (R (R Z4947 u22 22) u76 76) u86 86),Z950,Z950⟩,⟨(R Z1920 u102 102),Z5741,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R Z4098 u76 76),(R Z7400 u88 88),(R u79 Z335 79)⟩,⟨Z1181,(R (R Z5080 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2144,Z6070,Z2144,Z2144⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6887 u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z512,Z4444,(R (R (R Z7565 u88 88) u116 116) u122 122),Z512⟩,⟨Z1387,Z5263,Z1387,Z1387⟩,⟨Z2344,Z6270,Z2344,Z2344⟩,⟨Z3325,(R Z7006 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z718,Z4782,(R Z7732 u122 122),Z718⟩,⟨(R u126 Z1536 126),(R (R Z5398 u22 22) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2544 49),Z6562,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3574,Z7109,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7144 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4819 u90 90),(R Z7773 u116 116),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),Z5461,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2635 113),Z6622,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3826,(R (R Z7254 u82 82) u116 116),(R u100 Z180 100)⟩,⟨Z980,(R Z4987 u76 76),Z980,Z980⟩,⟨(R Z2002 u40 40),Z5864,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z6777,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4176,(R (R Z7498 u88 88) u116 116),(R u104 Z383 104)⟩,⟨Z1273,Z5146,Z1273,Z1273⟩,⟨(R (R Z2186 u108 108) u122 122),Z6118,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3232 63),(R Z6913 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4652,(R Z7602 u116 116),(R u15 Z619 15)⟩,⟨Z1409,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1409,Z1409⟩,⟨Z2387,(R Z6370 u88 88),Z2387,Z2387⟩,⟨Z3412,(R Z7043 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7177 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4899,(R Z7849 u116 116),(R u79 Z787 79)⟩,⟨(R u100 Z1753 100),(R Z5529 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),(R Z6702 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R (R Z7292 u82 82) u122 122),(R u65 Z237 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5038 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5998,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3037 63),Z6808,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4266 u22 22) u86 86),(R (R Z7519 u88 88) u116 116),(R u65 Z446 65)⟩,⟨Z1297,(R (R Z5200 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u44 Z2245 44),(R Z6170 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3257 127),(R Z6951 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,Z4724,Z7646,Z680⟩,⟨Z1447,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1447,Z1447⟩,⟨(R Z2503 u108 108),(R Z6438 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3462,(R Z7068 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3730,(R (R Z7207 u82 82) u88 88),(R u65 Z68 65)⟩,⟨(R Z886 u22 22),(R Z4932 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5632,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2806,Z6727,Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4052 u76 76),Z7353,(R (R Z299 u86 86) u102 102)⟩,⟨Z1141,Z5065,Z1141,Z1141⟩,⟨Z2130,Z6042,Z2130,Z2130⟩,⟨(R u44 Z3091 44),(R Z6847 u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z482,(R (R Z4304 u22 22) u86 86),(R Z7542 u88 88),Z482⟩,⟨Z1362,(R Z5227 u90 90),Z1362,Z1362⟩,⟨Z2317,(R Z6211 u82 82),Z2317,Z2317⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6981 u122 122),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z706,Z4757,(R Z7694 u116 116),Z706⟩,⟨Z1496,(R (R Z5367 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R Z6523 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,Z7095,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z7227 u82 82),Z139⟩,⟨Z961,(R (R Z4952 u76 76) u90 90),Z961,Z961⟩,⟨(R u38 Z1931 38),Z5818,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2872,(R (R Z6750 u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z344 79),(R Z4108 u76 76),Z7413,(R u79 Z344 79)⟩,⟨Z1190,(R (R Z5084 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u44 Z2148 44),(R Z6089 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3164 127),Z6891,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4464,Z7578,(R u15 Z531 15)⟩,⟨Z1392,Z5285,Z1392,Z1392⟩,⟨(R u38 Z2350 38),Z6298,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3341,(R Z7013 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z722,(R (R Z4787 u22 22) u86 86),Z7742,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5404 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6570,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,Z7118,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7151 u122 122),(R u65 Z21 65)⟩,⟨Z758,Z4852,(R Z7794 u116 116),Z758⟩,⟨Z1659,Z5490,Z1659,Z1659⟩,⟨Z2665,(R Z6662 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z194,Z3832,(R (R Z7264 u82 82) u122 122),Z194⟩,⟨Z984,(R Z5000 u76 76),Z984,Z984⟩,⟨(R u104 Z2009 104),Z5958,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2961 u122 122),Z6791,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4190 u22 22) u86 86),(R Z7502 u88 88),(R u104 Z397 104)⟩,⟨(R Z1283 u90 90),Z5174,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2191 44),Z6131,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3237 63),(R Z6918 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4668,Z7619,(R u15 Z634 15)⟩,⟨Z1413,(R (R Z5319 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6390 u88 88) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7049 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z7186 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z794 79),(R (R Z4907 u76 76) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1782,(R Z5540 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2739 113),(R Z6710 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3884,(R Z7309 u88 88),Z247⟩,⟨(R Z1046 u22 22),(R Z5044 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z6015,Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6814,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4284 u22 22) u86 86),(R Z7523 u88 88),(R u65 Z452 65)⟩,⟨Z1301,(R (R Z5204 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u44 Z2252 44),(R (R Z6179 u82 82) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3261 127),(R Z6957 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,(R Z4736 u76 76),(R Z7651 u122 122),Z690⟩,⟨Z1466,(R (R Z5344 u22 22) u86 86),Z1466,Z1466⟩,⟨(R u49 Z2514 49),Z6458,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R Z7081 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R (R Z7213 u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z917,(R (R (R Z4937 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨(R u38 Z1873 38),Z5728,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2834 127),(R Z6731 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7361 u122 122),(R u15 Z308 15)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨Z2135,Z6054,Z2135,Z2135⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6871 u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z492,Z4356,(R Z7553 u88 88),Z492⟩,⟨Z1369,(R Z5231 u90 90),Z1369,Z1369⟩,⟨Z2328,(R (R Z6223 u82 82) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3299 127),(R Z6991 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,Z4769,Z7706,Z710⟩,⟨Z1501,(R (R Z5371 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2536 113),Z6535,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3542,Z7099,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z153,Z3773,(R Z7234 u82 82),Z153⟩,⟨Z967,(R Z4960 u76 76),Z967,Z967⟩,⟨(R u38 Z1941 38),Z5828,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2884 u40 40),(R Z6754 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z354,(R Z4116 u76 76),(R Z7458 u116 116),Z354⟩,⟨Z1200,Z5098,Z1200,Z1200⟩,⟨(R u44 Z2152 44),Z6094,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u126 Z3212 126),(R Z6898 u116 116),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4500,Z7586,(R u79 Z556 79)⟩,⟨Z1397,Z5293,Z1397,Z1397⟩,⟨(R u38 Z2357 38),Z6318,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3357,(R Z7026 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4793 u22 22) u86 86),(R Z7747 u122 122),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5409 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6587,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3613,Z7124,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7167 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4883,Z7813,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5503,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6670 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3848,(R Z7270 u82 82),(R u1 Z212 1)⟩,⟨Z988,(R Z5008 u76 76),Z988,Z988⟩,⟨Z2029,(R Z5974 u88 88),Z2029,Z2029⟩,⟨(R Z2986 u62 62),(R Z6796 u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u1 Z415 1),Z4230,(R Z7508 u88 88),(R u1 Z415 1)⟩,⟨Z1289,Z5183,Z1289,Z1289⟩,⟨Z2230,Z6139,Z2230,Z2230⟩,⟨(R u127 Z3248 127),(R Z6932 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4686,(R Z7629 u122 122),(R u79 Z648 79)⟩,⟨Z1429,(R (R Z5325 u22 22) u86 86),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6402,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R Z7054 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R (R Z7199 u82 82) u116 116),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5568 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,Z6715,Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3988 u22 22) u86 86),(R Z7318 u88 88),(R Z268 u22 22)⟩,⟨(R Z1070 u86 86),(R Z5051 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,Z6021,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6826 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z465,(R (R Z4292 u22 22) u86 86),(R (R Z7530 u88 88) u122 122),Z465⟩,⟨Z1305,Z5211,Z1305,Z1305⟩,⟨(R u44 Z2261 44),(R Z6190 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3270 63),(R Z6968 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z4744 u76 76),Z7665,Z694⟩,⟨Z1480,(R (R Z5350 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z6486,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z7085 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R Z7217 u82 82),(R u65 Z115 65)⟩,⟨Z940,(R (R (R Z4941 u22 22) u76 76) u86 86),Z940,Z940⟩,⟨Z1911,Z5735,Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6737,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),(R Z7374 u116 116),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2139 44),Z6063,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3136 63),(R Z6881 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4408 u90 90),(R (R Z7561 u88 88) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1376,Z5245,Z1376,Z1376⟩,⟨Z2339,(R (R Z6231 u82 82) u122 122),Z2339,Z2339⟩,⟨Z3319,Z6997,Z3319,Z3319⟩⟩,⟨⟨Z714,Z4778,(R Z7727 u116 116),Z714⟩,⟨(R (R Z1522 u22 22) u62 62),(R (R Z5393 u22 22) u86 86),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R u113 Z2540 113),Z6547,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3551,Z7105,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3795,(R Z7238 u82 82),(R Z164 u36 36)⟩,⟨Z972,(R (R Z4966 u76 76) u90 90),Z972,Z972⟩,⟨(R (R u38 Z1946 38) u40 40),Z5843,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6760 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z365,(R (R Z4127 u22 22) u86 86),(R Z7488 u122 122),Z365⟩,⟨(R Z1204 u22 22),(R Z5111 u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2156,(R Z6102 u82 82),Z2156,Z2156⟩,⟨(R u126 Z3219 126),(R (R Z6903 u82 82) u88 88),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u44 Z574 44),Z4542,Z7591,(R u44 Z574 44)⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨(R Z2371 u62 62),(R Z6346 u122 122),(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨Z3380,(R (R Z7035 u116 116) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4797 u22 22) u86 86),(R Z7758 u122 122),(R u79 Z743 79)⟩,⟨Z1627,(R (R Z5415 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u49 Z2597 49),Z6594,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,Z7129,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7136 u122 122),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4810,(R (R Z7767 u116 116) u122 122),(R u79 Z748 79)⟩,⟨Z1644,(R Z5427 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2632 113),Z6615,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3813,(R (R Z7247 u82 82) u122 122),(R u100 Z174 100)⟩,⟨Z977,(R (R Z4976 u76 76) u90 90),Z977,Z977⟩,⟨Z1989,Z5857,Z1989,Z1989⟩,⟨(R u49 Z2921 49),Z6767,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z377 u40 40),Z4164,(R Z7493 u88 88),(R Z377 u40 40)⟩,⟨Z1247,Z5143,Z1247,Z1247⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6114 u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3227 126),(R Z6908 u82 82),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u44 Z585 44),Z4626,Z7597,(R u44 Z585 44)⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨Z2381,(R Z6362 u88 88),Z2381,Z2381⟩,⟨Z3397,(R Z7040 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R (R Z7174 u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4891,(R Z7839 u122 122),(R u15 Z767 15)⟩,⟨Z1712,(R Z5517 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6695,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R (R Z7289 u82 82) u122 122),(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5032 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2065 104),Z5991,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3018,(R (R Z6803 u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z7513 u88 88),(R u65 Z437 65)⟩,⟨Z1294,(R (R Z5195 u22 22) u86 86),Z1294,Z1294⟩,⟨(R Z2240 u108 108),(R Z6159 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3253 127),(R Z6948 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4714,(R Z7642 u122 122),(R u79 Z660 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5333 u22 22) u86 86) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),Z6414,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3456,Z7062,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R (R Z7204 u82 82) u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z5581 u90 90),Z1817,Z1817⟩,⟨(R u126 Z2781 126),Z6722,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4036,(R Z7340 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1129,(R Z5059 u90 90),Z1129,Z1129⟩,⟨Z2113,Z6030,Z2113,Z2113⟩,⟨(R u44 Z3085 44),Z6844,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z478,(R (R Z4299 u22 22) u86 86),(R Z7537 u88 88),Z478⟩,⟨Z1343,(R Z5222 u90 90),Z1343,Z1343⟩,⟨Z2300,(R Z6202 u82 82),Z2300,Z2300⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6978,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z703,Z4751,(R Z7687 u122 122),Z703⟩,⟨Z1492,(R (R Z5361 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2529 113),Z6503,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3501,(R (R Z7092 u88 88) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R (R Z7224 u82 82) u116 116),(R u65 Z128 65)⟩,⟨Z951,(R (R (R Z4948 u22 22) u76 76) u86 86),Z951,Z951⟩,⟨(R Z1922 u102 102),Z5748,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6745 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),(R Z4100 u76 76),(R (R Z7408 u88 88) u116 116),(R u79 Z340 79)⟩,⟨Z1187,(R (R Z5081 u22 22) u86 86),Z1187,Z1187⟩,⟨Z2145,Z6071,Z2145,Z2145⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6888,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4456,(R (R Z7566 u88 88) u122 122),(R u15 Z518 15)⟩,⟨Z1388,Z5264,Z1388,Z1388⟩,⟨Z2345,(R Z6282 u116 116),Z2345,Z2345⟩,⟨Z3327,Z7007,Z3327,Z3327⟩⟩,⟨⟨Z719,(R (R Z4784 u22 22) u86 86),Z7733,Z719⟩,⟨(R u126 Z1542 126),(R (R Z5399 u22 22) u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2545 49),Z6563,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,Z7112,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7146,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4822 u90 90),(R Z7784 u116 116),(R u79 Z752 79)⟩,⟨Z1655,Z5462,Z1655,Z1655⟩,⟨(R u113 Z2636 113),Z6623,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3829,(R Z7255 u82 82),(R u100 Z183 100)⟩,⟨Z981,(R Z4988 u76 76),Z981,Z981⟩,⟨(R u104 Z2004 104),Z5869,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4180,(R Z7499 u88 88),(R u104 Z386 104)⟩,⟨Z1274,Z5165,Z1274,Z1274⟩,⟨(R Z2187 u122 122),Z6119,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3233 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4656,(R Z7604 u122 122),(R u15 Z621 15)⟩,⟨Z1410,(R (R Z5314 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u126 Z2390 126),(R Z6378 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7044 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z7178 u82 82),Z35⟩,⟨(R u79 Z788 79),Z4901,(R (R Z7850 u116 116) u122 122),(R u79 Z788 79)⟩,⟨(R u100 Z1754 100),(R Z5535 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2732 113),(R Z6703 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R Z7293 u88 88),(R u65 Z238 65)⟩,⟨Z1037,(R Z5039 u76 76),Z1037,Z1037⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6006,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3045 127),Z6809,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4270 u22 22) u86 86),(R Z7520 u88 88),(R u65 Z447 65)⟩,⟨Z1298,(R (R Z5201 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u44 Z2246 44),(R Z6171 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3258 127),(R Z6953 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z681,(R Z4733 u76 76),Z7648,Z681⟩,⟨Z1452,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6442,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,Z7069,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R (R Z7209 u82 82) u88 88),(R u65 Z70 65)⟩,⟨(R Z887 u22 22),(R Z4933 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5634,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2814 63),(R Z6728 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,(R Z4054 u76 76),Z7356,Z300⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨Z2131,Z6043,Z2131,Z2131⟩,⟨Z3093,(R Z6853 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z483,(R (R Z4306 u22 22) u86 86),(R (R Z7543 u88 88) u116 116),Z483⟩,⟨Z1363,(R Z5228 u90 90),Z1363,Z1363⟩,⟨Z2318,(R Z6218 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3295 127),Z6983,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z707,Z4761,(R Z7696 u122 122),Z707⟩,⟨Z1497,(R (R Z5368 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z6530 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7228 u82 82),Z141⟩,⟨Z964,(R Z4953 u76 76),Z964,Z964⟩,⟨(R u38 Z1932 38),Z5819,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2877,(R Z6751 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z346 79),(R Z4110 u76 76),(R Z7422 u122 122),(R u79 Z346 79)⟩,⟨Z1191,(R (R Z5085 u22 22) u86 86),Z1191,Z1191⟩,⟨(R u44 Z2149 44),(R Z6090 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),Z6892,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,Z7580,(R u79 Z550 79)⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨Z2352,Z6302,Z2352,Z2352⟩,⟨Z3351,Z7014,Z3351,Z3351⟩⟩,⟨⟨Z723,(R (R Z4788 u22 22) u86 86),Z7744,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5405 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6571,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,Z7119,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7159,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4855,(R (R Z7795 u116 116) u122 122),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5491,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6663 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R Z7266 u82 82),(R u1 Z200 1)⟩,⟨Z985,(R Z5004 u76 76),Z985,Z985⟩,⟨(R u104 Z2010 104),Z5959,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2968,(R Z6793 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4191 u22 22) u86 86),(R Z7503 u88 88),(R Z400 u88 88)⟩,⟨(R Z1285 u90 90),Z5175,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2198 44),Z6134,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3238 63),Z6921,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4678,(R Z7620 u116 116),(R u79 Z645 79)⟩,⟨Z1414,(R (R Z5320 u22 22) u86 86),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6391 u88 88) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R (R Z7050 u82 82) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R (R Z7187 u82 82) u122 122),(R u1 Z39 1)⟩,⟨(R Z810 u76 76),(R Z4910 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1786 u36 36),(R Z5559 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6711 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3885,(R Z7310 u88 88),Z249⟩,⟨(R Z1048 u22 22),(R Z5045 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,(R Z6017 u116 116),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z6815 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R (R Z4286 u22 22) u86 86),(R Z7527 u88 88),Z455⟩,⟨Z1302,(R (R Z5205 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u44 Z2254 44),(R Z6182 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3262 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z691,(R (R Z4737 u76 76) u90 90),(R Z7657 u116 116),Z691⟩,⟨Z1470,(R (R Z5345 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6470,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z7082 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u1 Z91 1)⟩,⟨Z922,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z922,Z922⟩,⟨(R u38 Z1874 38),Z5732,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2837 127),(R Z6734 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7367 u116 116),(R u15 Z309 15)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨Z2136,Z6055,Z2136,Z2136⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6873 u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z503,Z4364,(R (R Z7554 u88 88) u116 116),Z503⟩,⟨Z1370,(R Z5232 u90 90),Z1370,Z1370⟩,⟨Z2329,(R Z6226 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3300 127),Z6992,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,(R Z4770 u90 90),(R Z7709 u116 116),Z711⟩,⟨Z1503,(R (R Z5390 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3545,Z7101,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z158,Z3774,(R (R Z7235 u82 82) u116 116),Z158⟩,⟨Z969,(R Z4962 u76 76),Z969,Z969⟩,⟨(R u38 Z1942 38),Z5833,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2885 u40 40),(R Z6755 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z356,Z4122,Z7459,Z356⟩,⟨Z1201,Z5100,Z1201,Z1201⟩,⟨Z2153,Z6095,Z2153,Z2153⟩,⟨(R u126 Z3213 126),Z6899,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R Z7587 u122 122),(R u79 Z557 79)⟩,⟨Z1398,Z5294,Z1398,Z1398⟩,⟨(R u38 Z2359 38),Z6326,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3359,(R Z7031 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4794 u22 22) u86 86),Z7755,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5410 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z6589 u116 116),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3614,(R Z7125 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7169 u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4884,(R Z7815 u116 116),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6671 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R (R Z7271 u82 82) u122 122),(R u1 Z213 1)⟩,⟨Z989,(R Z5009 u76 76),Z989,Z989⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5975 u88 88),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2988 u62 62),(R Z6797 u88 88),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4238,(R (R Z7509 u88 88) u116 116),(R u1 Z420 1)⟩,⟨Z1290,Z5185,Z1290,Z1290⟩,⟨Z2231,Z6146,Z2231,Z2231⟩,⟨(R u127 Z3249 127),(R Z6943 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4696,(R Z7630 u116 116),(R u79 Z656 79)⟩,⟨Z1438,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6407,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,Z7055,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,(R Z7200 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5569 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2753,Z6716,Z2753,Z2753⟩⟩,⟨⟨Z275,Z4006,(R (R Z7319 u88 88) u122 122),Z275⟩,⟨(R Z1071 u86 86),(R Z5052 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,Z6022,Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z6828 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R (R Z4294 u22 22) u86 86),(R Z7531 u88 88),Z471⟩,⟨Z1306,Z5215,Z1306,Z1306⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6194 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3271 63),Z6969,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4745 u76 76),(R Z7677 u122 122),Z695⟩,⟨Z1481,(R (R Z5352 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z6490 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R Z7086 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R Z7218 u82 82),(R u65 Z116 65)⟩,⟨Z941,(R (R (R Z4944 u22 22) u76 76) u86 86),Z941,Z941⟩,⟨Z1912,Z5736,Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z6738,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4080 u76 76),(R Z7387 u122 122),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R (R Z5075 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2140 44),Z6066,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3140 63),(R (R Z6882 u116 116) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4428,(R Z7562 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1377,Z5251,Z1377,Z1377⟩,⟨Z2341,(R Z6238 u88 88),Z2341,Z2341⟩,⟨Z3320,(R Z6998 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4779,(R Z7729 u122 122),Z715⟩,⟨(R (R Z1526 u22 22) u62 62),(R (R Z5394 u22 22) u86 86),(R (R Z1526 u22 22) u62 62),(R (R Z1526 u22 22) u62 62)⟩,⟨Z2541,Z6555,Z2541,Z2541⟩,⟨Z3553,(R Z7106 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3797,(R Z7240 u82 82),(R Z165 u36 36)⟩,⟨Z973,(R (R Z4968 u76 76) u90 90),Z973,Z973⟩,⟨(R (R u38 Z1947 38) u40 40),Z5844,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z2912,(R (R Z6761 u82 82) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z367,(R Z4136 u90 90),(R Z7489 u88 88),Z367⟩,⟨Z1207,(R Z5112 u90 90),Z1207,Z1207⟩,⟨Z2167,(R Z6103 u82 82),Z2167,Z2167⟩,⟨(R u126 Z3223 126),(R Z6904 u82 82),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z579,Z4546,Z7593,Z579⟩,⟨Z1402,Z5299,Z1402,Z1402⟩,⟨Z2375,(R Z6347 u122 122),Z2375,Z2375⟩,⟨Z3392,(R Z7036 u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R Z4799 u90 90),(R Z7763 u116 116),(R u79 Z744 79)⟩,⟨Z1628,(R Z5418 u90 90),Z1628,Z1628⟩,⟨(R u49 Z2598 49),Z6595,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,Z7131,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35600 ok35600)
