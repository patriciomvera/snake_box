import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 1044943972181082182) (lf 57349)) (node (lf 90068884532266470469812234) (lf 138553095848026) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998050958) (lf 105014769614890) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 846758099175309332) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (node (lf 1369155862459154472) (lf 1116985074618368040) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 6510288983) (lf 120952655151184) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950943288) (lf 103361341259812) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14496825494) (lf 927848738104918074) (lf 14496825494) (lf 14496825494)) (node (lf 35738222026797) (lf 8855401038958056620110) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 127550328438792) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 891806191956049962) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 138549740404776) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 122604942032908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 1099005860212703240) (lf 8121098345) (lf 8121098345)) (node (lf 3244331) (lf 127550597431352) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3211625) (lf 9003002010946742485066) (lf 1335431)) (node (lf 3020251173) (lf 6715389547731715719196) (lf 3020251173) (lf 3020251173)) (node (lf 102158438020456222074355730) (lf 103360469008444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 9002920916466635718676) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 16644595832) (lf 13892706443) (lf 13892706443)) (node (lf 12617924756) (lf 9150404810258172526636) (lf 12617924756) (lf 12617924756)) (node (lf 104576584825608357357961242) (lf 1098993765584724050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186392) (lf 111056043720740) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537050976269) (lf 131954482479188) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 1117015860944044116) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 5369167880) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 972875381953134642) (lf 8657969249) (lf 8657969249))) (node (node (lf 10773348923201055662114) (lf 113261375242286) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5973270537) (lf 891794096455729172) (lf 5973270537) (lf 5973270537)) (node (lf 1117024664621465768) (lf 76973061996556) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3277113) (lf 972880879511273532) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 134148204101712) (lf 2483200005)) (node (lf 59927477723173) (lf 1134992876326518812) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 1044957722250641476) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 9003056024455457079316) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161436819) (lf 774711499381112872) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161190) (lf 9150666019036560490540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 1099005867393450088) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 127550597431332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 1080987068958376032) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 76972189384712) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1098981670956531720) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 107757508788280) (lf 3252619) (lf 3252619))) (node (node (lf 8486285992611741450374) (lf 136351656640566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175256455500754599946) (lf 93464864047140) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 909804095912099852) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 891820485607211076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 891803995751956615) (lf 3441023) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403384971431) (lf 9297933724652820332584) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 108864469827654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 97861903990820) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 9298239979323086733370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 891794094777597960) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 91266713518118) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 119857237147676) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 122609103093768) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 111056043720712) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 115454224498744) (lf 3391773) (lf 3391773))) (node (node (lf 31338833158153) (lf 136353267253326) (lf 31338833158153) (lf 31338833158153)) (node (lf 14765605004) (lf 12818677796) (lf 14765605004) (lf 14765605004)) (node (lf 16175194287) (lf 945837291111481364) (lf 16175194287) (lf 16175194287)) (node (lf 3227987) (lf 8117540277710028996676) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 972886378411655238) (lf 90119)) (node (lf 102815948431499) (lf 136355548954736) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965263) (lf 122606955888682) (lf 7583965263) (lf 7583965263)) (node (lf 17181843688) (lf 882786896194338836) (lf 17181843688) (lf 17181843688))) (node (node (lf 1206988891270258692) (lf 13826023502) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11289920815357025861650) (lf 8855419032465845207080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769429) (lf 127558314950736) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955257345633878072) (lf 945863679390810148) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 9150566958536455831630) (lf 68723570860077) (lf 68723570860077)) (node (lf 106389051217826615441096736) (lf 972868784883023880) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023647) (lf 93465736773674) (lf 2023647) (lf 2023647))) (node (node (lf 15100813469) (lf 105564659515436) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 891789698409218060) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 7231790286609372577804) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457327) (lf 7969876248729490063420) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3309933) (lf 1044950569250865232) (lf 1597579)) (node (lf 33538124898341) (lf 8264979100320919928860) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 891820491177246788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 1044916484390387732) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1044953867785855064) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 127550328799268) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 981902379597906006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559213) (lf 9298140915524447191126) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 127550328602632) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1098976173398556722) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 122605479264276) (lf 5436383241) (lf 5436383241)) (node (lf 8255283307) (lf 801717704855011340) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 1098981670956695612) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 990907373990936658) (lf 13221601413)) (node (lf 103365704237196) (lf 9298167905236374257692) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076821) (lf 1099000917779185732) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028069) (lf 882796790993436708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243039678521843730) (lf 963877533915988008) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 35737953558569) (lf 8855301942174068244526) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 76969572139016) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 882796790993584166) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6936696433977169445004) (lf 1117024662070427760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 6375637000) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 972885277557686280) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 1044942872669356088) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 136351925076026) (lf 2751782949) (lf 2751782949)) (node (lf 15772278987) (lf 122608700391460) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 1044912086343876620) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162443) (lf 8117477227315245695044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2885787659) (lf 10940022812) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 8264961092519480180776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 111063492853834) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 5369167908) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 1135014320024813612) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 8043744292016778559552) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 81371108376584) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 7748434245155675324458) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826977) (lf 138548935098396) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 115455096930312) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 120952453726216) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 7248412728) (lf 3359007) (lf 3359007))) (node (node (lf 7046897705) (lf 15033172052) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139655) (lf 860290894061338662) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 9002758786880050085908) (lf 16040911023) (lf 16040911023)) (node (lf 3424597) (lf 990899677409542212) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 9003056051943247773766) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 6715371533333206204444) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 1044932977064927282) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 882786898073387028) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 9298275998224501112872) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 134148203995216) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283625) (lf 1098986069003108388) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 9298276019115222040654) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890961569) (lf 891806189405683720) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445859000902036996286) (lf 97861904039986) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 119858310889516) (lf 303139) (lf 303139)) (node (lf 5436399685) (lf 1098955282677751820) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803301) (lf 76969572335628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326257) (lf 9002893916859104002108) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1044953867785797712) (lf 1089541)) (node (lf 59926403964941) (lf 8265006121918684200988) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076883) (lf 107764957970500) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867109) (lf 8117513229723985657876) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 9298023798844391161900) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1098997064119607384) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 990907372917112868) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 1117010368419266646) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 9150593986731289870426) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876131) (lf 891816085010481160) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 891816085010481208) (lf 17249018081) (lf 17249018081))) (node (node (lf 100617059377319) (lf 102266795671606) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159889) (lf 990873288258060308) (lf 7047159889) (lf 7047159889)) (node (lf 7181262891) (lf 972854491232010252) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 9003002003250161090620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 9003002018643323879512) (lf 2617319431)) (node (lf 103365704237196) (lf 6862963506918730334248) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045637) (lf 122608834707526) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863588) (lf 1044926379994693668) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312403) (lf 878297596391964716) (lf 10537312403) (lf 10537312403)) (node (lf 1405158271937331240) (lf 8043744286519220420662) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 53332555767837) (lf 909804095508938760) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 846767994779959334) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 94568469331996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362543137) (lf 6375800840) (lf 4362543137) (lf 4362543137)) (node (lf 7315693605) (lf 1098986069003108360) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 945864778902454328) (lf 3195149) (lf 3195149))) (node (node (lf 3825541159) (lf 119859653066816) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 12818448420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 990868891083964428) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 990899676335702084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10403029131) (lf 11544059948) (lf 10403029131) (lf 10403029131)) (node (lf 7583686701) (lf 9150422822457658785832) (lf 7583686701) (lf 7583686701)) (node (lf 8191327264458147414166) (lf 1004421477716131914) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 7248216100) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 9298239982621621616704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 3758391304) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 972870983906426922) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 102265856147496) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 120952655151112) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 990907372917112840) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 1098993765584617528) (lf 3195173) (lf 3195173))) (node (node (lf 15570641062) (lf 119861129461846) (lf 15570641062) (lf 15570641062)) (node (lf 100949364644900102929465358) (lf 105014501179430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 945837291111645204) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490135) (lf 1098986069003436100) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1044946171204337738) (lf 1335429)) (node (lf 8633859947400709554314) (lf 8264898035527627112476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 122608834625592) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 891794097328144404) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907278172292) (lf 15033983072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12685041813) (lf 8855220876281263800364) (lf 12685041813) (lf 12685041813)) (node (lf 136354476007638) (lf 1004423677276291154) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812360920) (lf 972886377069330468) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 1008926169741606996) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 103358120001544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 882803390747803698) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 138550008840236) (lf 1368227) (lf 1368227)) (node (lf 5973352519) (lf 1004396185324437524) (lf 5973352519) (lf 5973352519)) (node (lf 1117024664621465828) (lf 76971182948364) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326259) (lf 891816087560699964) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 120953527566416) (lf 4630585349)) (node (lf 4094009357) (lf 8265069172313467502620) (lf 4094009357) (lf 4094009357)) (node (lf 51132995625029) (lf 1004418178778546244) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 9002983966861419020308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 1116987273641623596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191345281055680184474) (lf 1098999263142862940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 1098997064119549988) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 1080983770423492698) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905906333) (lf 107764958093380) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892515) (lf 972880879511109640) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 1044938474622779448) (lf 17248821441) (lf 17248821441))) (node (node (lf 127005875314855) (lf 117659958689846) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593296452) (lf 1098983322371915796) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16846250155) (lf 882782498147827724) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 7748524331441874059332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 1098999263142969436) (lf 13355835527)) (node (lf 7449468971) (lf 7895981175048344272936) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 990900776048754758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 93463857414180) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220741) (lf 878304193461829676) (lf 1220741) (lf 1220741)) (node (lf 67624059232307) (lf 8265069188806141919290) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839366271999406669852) (lf 81366276538376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245789) (lf 945847186716491814) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 105563585773596) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 122608700391432) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 990900775847247880) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 108858899480632) (lf 3326221) (lf 3326221))) (node (node (lf 57728185999399) (lf 138551351017536) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 120952655151140) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 846758097832935444) (lf 7449731119) (lf 7449731119)) (node (lf 3211601) (lf 7969939303522319876164) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 4362444841) (lf 9298023796645367906344) (lf 4362444841) (lf 4362444841)) (node (lf 1777753) (lf 1098989367538212938) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 103359462211620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10738647188) (lf 981891933365026870) (lf 10738647188) (lf 10738647188)) (node (lf 9224227824150620029082) (lf 1080977167783460942) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 111055640756232) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 8117450191423830261802) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 117659019165736) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 7248535560) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1044956066809085960) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1098997064119550008) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 105014501408806) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194641) (lf 81371108671508) (lf 7584194641) (lf 7584194641)) (node (lf 3490139) (lf 9002920943954426413126) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3293533) (lf 108858899562566) (lf 90117)) (node (lf 102816082665643) (lf 131956428636256) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071978770998018190) (lf 93464864358442) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175186152) (lf 846758101054357524) (lf 16175186152) (lf 16175186152))) (node (node (lf 1206988890263601156) (lf 12886237248) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369155863667114024) (lf 1134999473396285480) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 66526963769431) (lf 122610311200848) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 1098981670956531748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14496825492) (lf 107214866645050) (lf 14496825492) (lf 14496825492)) (node (lf 35738222026781) (lf 9150548944137946316878) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 7248052232) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 909820588586516522) (lf 2056431) (lf 2056431))) (node (node (lf 6510092321) (lf 95669054717996) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 860278797688422412) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 666609713080860684) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 134148204101688) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3178861) (lf 1044946171472969802) (lf 1597575)) (node (lf 4094009387) (lf 774704903452196892) (lf 4094009387) (lf 4094009387)) (node (lf 133605361377491) (lf 945859282216828988) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 945837291111841812) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 16912769148) (lf 11745222791) (lf 11745222791)) (node (lf 16376103090) (lf 9297996777246626889772) (lf 16376103090) (lf 16376103090)) (node (lf 104576584825608357357895706) (lf 1099000918718709842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968664) (lf 115454224498724) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 51129237020685) (lf 136347495596067) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 1135030259721961556) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 115454224302088) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 990889780731052082) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274378863047984037892) (lf 11677630510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047012361) (lf 1004411578487455764) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621449384) (lf 747674509326467084) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 990895278289190972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 8117540285406610391122) (lf 4630683653)) (node (lf 59926403915789) (lf 8043744272225569259548) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 107759388057668) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1098959680724369428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 878296496611885096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 9298239971626505338924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555817045) (lf 134148204101727) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 1099005860212703268) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1117015865977405536) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 81370235961352) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 891820483057057800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 945863679390810168) (lf 3285391) (lf 3285391))) (node (node (lf 8486322021408760414342) (lf 138550679928886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 122606955348004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 945832893065330700) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 9002902928456405270596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188972292462395396) (lf 3473791) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 855780147877691534) (lf 7084333443002902364200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 122608834936902) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 103358120001572) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 1008913530458210348) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 7896134310629814681664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 81369229328392) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 1098969576328790054) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 123155772080156) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 12818448392) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 111057922768904) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 118753162035256) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999397) (lf 138552290541646) (lf 57728185999397) (lf 57728185999397)) (node (lf 120959836651660) (lf 14966161444) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 972858889278357524) (lf 16040943823) (lf 16040943823)) (node (lf 3277139) (lf 8560262135479863541828) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 8560280150977884684358) (lf 155655)) (node (lf 129205167038635) (lf 138554572243056) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 882803389875388466) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 7748515297854340235284) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049483) (lf 1335380) (lf 95118293049483) (lf 95118293049483)) (node (lf 12550856883) (lf 9150593959243499175976) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 12818677840) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 972885277557686308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 9298140911126400680014) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 1044926379994693640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 1098971775352045610) (lf 2023615) (lf 2023615))) (node (node (lf 1581217) (lf 113261241024556) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 76972189941772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 666609716033650700) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 8117450201319434911804) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3342701) (lf 115455969345616) (lf 1335443)) (node (lf 24741897609229) (lf 8855274910680699322396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089988771729391762) (lf 891820484734795844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 81371108868116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 8265006130714777223212) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1044957723592818776) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 7248412708) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 1008923975214694486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 8855446079352376918102) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 7248216072) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 9003001997752602951730) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239724216359) (lf 131953073193006) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159877) (lf 945837291984273428) (lf 7047159877) (lf 7047159877)) (node (lf 7315742795) (lf 882782497342423052) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 8560262131081817030716) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 9003002015344788996178) (lf 13221666949)) (node (lf 12617883818) (lf 9298239962830412316700) (lf 12617883818) (lf 12617883818)) (node (lf 64327403610181) (lf 909835989198389318) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980582645) (lf 91264834125860) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243039678052057092) (lf 1008913530189774888) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 9298023799943902789678) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 846753699786227720) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 891803990382542886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 1135039060579942512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 14965571592) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 990899676335603720) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 107759387836472) (lf 3227913) (lf 3227913))) (node (node (lf 31338833174565) (lf 113262583201856) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 108864469516324) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 76973062357004) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244363) (lf 9002920942854914785348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033271307) (lf 13087506460) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 8855256902879259574312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 111057050402890) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 118753161838628) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 8265123235300205346880) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 1098959680723648520) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609204125884) (lf 9002812842170206535722) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269911) (lf 94569274638376) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 122609640030216) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 127550328799240) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 134148203872312) (lf 3440927) (lf 3440927))) (node (node (lf 7046766601) (lf 16107044948) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806795) (lf 882810541465698342) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040714415) (lf 9002776801278559600660) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 9003002007648207601732) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 945866977925791818) (lf 1106053)) (node (lf 129204361715851) (lf 6862945485923151052828) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 107758515421240) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 9002893894868871446548) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 14631067738) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 6862972516317008347180) (lf 16308986035) (lf 16308986035)) (node (lf 15101272279) (lf 972892974609006674) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283609) (lf 909835981346619428) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 981897981551394894) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 981902372551442516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564942040) (lf 93463857414152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 972875381952938034) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 123156845821996) (lf 319523) (lf 319523)) (node (lf 5973270597) (lf 81370236092436) (lf 5973270597) (lf 5973270597)) (node (lf 132506789388457) (lf 846753699786424332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162419) (lf 891816085681651772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3506545) (lf 118754504278096) (lf 872488965)) (node (lf 4094009381) (lf 8855301932278463594524) (lf 4094009381) (lf 4094009381)) (node (lf 48933972369477) (lf 107758515519556) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 945837292856688660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 8265069181109560524844) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 1099000919121363032) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 1098993765584617508) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186389) (lf 1135024766928781398) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 9298167939321234718810) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 909830483788398600) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 103359462211640) (lf 17249018049) (lf 17249018049))) (node (node (lf 96218610196615) (lf 105565330604086) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973352457) (lf 1004423673115541524) (lf 5973352457) (lf 5973352457)) (node (lf 16040943819) (lf 76973062160396) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 1044938474891575356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 1098997064119713880) (lf 4764803079)) (node (lf 12617883788) (lf 7084324435803647606824) (lf 12617883788) (lf 12617883788)) (node (lf 51132995510293) (lf 1004418178912763974) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 91266713174052) (lf 2023543) (lf 2023543))) (node (node (lf 1220755) (lf 819749701120606252) (lf 1220755) (lf 1220755)) (node (lf 1405189058262908968) (lf 864793388674187322) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057693) (lf 76971182751752) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 882796791798988838) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 95667980976156) (lf 270363) (lf 270363)) (node (lf 8657575993) (lf 14965735432) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 108857020432392) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 972886377069330488) (lf 3244301) (lf 3244301))) (node (node (lf 2751782921) (lf 123158187999296) (lf 2751782921) (lf 2751782921)) (node (lf 14832722117) (lf 6375997476) (lf 14832722117) (lf 14832722117)) (node (lf 7584210991) (lf 1044912086612508684) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 1044942872669454404) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 4362461225) (lf 9297996775047603634216) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061571222) (lf 1004423676739420234) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 134148203675684) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 963883575726997582) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 103358119837704) (lf 794719) (lf 794719)) (node (lf 974943) (lf 846770193803214890) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 105564391079976) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 127556167467016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 1098993765584617480) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 990910671452045368) (lf 3227941) (lf 3227941))) (node (node (lf 15570641062) (lf 123159664394326) (lf 15570641062) (lf 15570641062)) (node (lf 100949364644900102929432590) (lf 91265841102886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211053) (lf 972858889278521364) (lf 7584211053) (lf 7584211053)) (node (lf 3211609) (lf 909835981749305414) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 111057922818122) (lf 1597573)) (node (lf 8633913990596238000266) (lf 8855193845887406506012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102157552558725185994768402) (lf 6375997496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 9002902902068126203924) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (node (lf 16443220147) (lf 9297942734051098345516) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 1044950569250971730) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1044943972181000228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187757) (lf 1080983764853276756) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909216) (lf 107756703383560) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 9002893911361545863218) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 100067235512366) (lf 1400995) (lf 1400995)) (node (lf 7047094343) (lf 122605479067668) (lf 7047094343) (lf 7047094343)) (node (lf 9150666052579048063144) (lf 972854491231846412) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359031) (lf 9002902924058358759484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1098999263142838352) (lf 1409392645)) (node (lf 7315365933) (lf 981870486714220572) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045651) (lf 972885278027612228) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 990873289130475540) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8855419034664868462636) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1099000919389798492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1044956066809085988) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 1117012562409111587) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401632412) (lf 115461539487826) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990891) (lf 990895278289027080) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 103361341259832) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 119858981978166) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1098959680724262932) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 882782500026875916) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 7969885260326791331908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 1099005860212736104) (lf 11208417415)) (node (lf 25841409253391) (lf 8264916056523206393896) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1004423676470984774) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 1044928579017981988) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312389) (lf 864785697394393132) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232299) (lf 1135009369000935482) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861148) (lf 81367618715656) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245757) (lf 972868784883367974) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778267) (lf 113260167282716) (lf 778267) (lf 778267)) (node (lf 1153027620231151776) (lf 108864469516296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638241477) (lf 1044943972181000200) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 1098987168514752568) (lf 3277077) (lf 3277077))) (node (node (lf 3825541157) (lf 13825114190) (lf 3825541157) (lf 3825541157)) (node (lf 14765605060) (lf 122610311200804) (lf 14765605060) (lf 14765605060)) (node (lf 16175194347) (lf 882786895388770324) (lf 16175194347) (lf 16175194347)) (node (lf 3293521) (lf 8117513256112264724548) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (node (lf 7583670313) (lf 8265069178910537269288) (lf 7583670313) (lf 7583670313)) (node (lf 53332287348821) (lf 115455096930384) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528305946681) (lf 972880879511109668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118757994446996) (lf 1008913531129298998) (lf 118757994446996) (lf 118757994446996)) (node (lf 9224227824150619963546) (lf 1117005965339295822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 5369004040) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 882798992701292586) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 123156577386536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5839118407) (lf 14966161416) (lf 5839118407) (lf 5839118407)) (node (lf 16577781927) (lf 120953527566344) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1044956066809086008) (lf 3162407) (lf 3162407))) (node (node (lf 32438747504683) (lf 123159932829786) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 1098983323579875366) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161873) (lf 1098959680723943444) (lf 7584161873) (lf 7584161873)) (node (lf 3178845) (lf 945864778902536262) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 1098987168514834502) (lf 155653)) (node (lf 96218878664843) (lf 136354475212896) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092016033906830) (lf 1004423674591936554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181843694) (lf 7305793440084505690132) (lf 17181843694) (lf 17181843694))) (node (node (lf 1206988891270258698) (lf 13087801408) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466419) (lf 8265105207707556298792) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 127556167467088) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 891820483057057828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 963877535123947578) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 9298122896727891165262) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800657) (lf 134148203511816) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056415) (lf 972870983906623530) (lf 2056415) (lf 2056415))) (node (node (lf 1319069) (lf 100067101294636) (lf 1319069) (lf 1319069)) (node (lf 118211393151111) (lf 122604942196748) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161833) (lf 666609714423037964) (lf 7584161833) (lf 7584161833)) (node (lf 3326251) (lf 7305793462074738245692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3244397) (lf 1098989367538319434) (lf 1204363)) (node (lf 3020251149) (lf 9297933718055750565916) (lf 3020251149) (lf 3020251149)) (node (lf 120410953375891) (lf 990895278490615868) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 972858889278717972) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (node (lf 16376021140) (lf 7600923344060025405484) (lf 16376021140) (lf 16376021140)) (node (lf 121510733439179) (lf 990910671653404760) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 118753162035236) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 136352529055828) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 8265123247394833252438) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 118753161838600) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 1044932977064804402) (lf 8657838145) (lf 8657838145))) (node (node (lf 10773348921001831055364) (lf 117659421818926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973352517) (lf 1004413777510744084) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 765688907835981836) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 1044938474622943292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 972892975481421906) (lf 4630814725)) (node (lf 59927477723149) (lf 8265123215508996046876) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076869) (lf 122608700719172) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114419) (lf 91263223513124) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220629) (lf 864783498371137576) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 8264979110216524578862) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057755) (lf 666609712007053320) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 134148204101668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730837) (lf 1135030262339436640) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 122605478772744) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 107757508788232) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 972885277557686328) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 105565599039546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 103360468844580) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 110016824881924623630630956) (lf 972854491232206860) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342663) (lf 909834882237677636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 8855220874082240544808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 1098987168514957382) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 107756703383588) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 1080971124496269356) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 8265069192104676802624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 945837291111350280) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975676) (lf 8560280133385698639910) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319055) (lf 131951865233436) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 6375997448) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 115454224498696) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 120952453726264) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 14362001492) (lf 57727112224777) (lf 57727112224777)) (node (lf 14765555852) (lf 134148203995172) (lf 14765555852) (lf 14765555852)) (node (lf 16040943791) (lf 990873288056274964) (lf 16040943791) (lf 16040943791)) (node (lf 3293523) (lf 972885278900027460) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 990900776921169990) (lf 155659)) (node (lf 129204227498123) (lf 138555109113976) (lf 129204227498123) (lf 129204227498123)) (node (lf 7584096337) (lf 1004410480989077554) (lf 7584096337) (lf 7584096337)) (node (lf 7986913395) (lf 7969876226739257507860) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246859) (lf 1597524) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 9298167911833444024360) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 7248535632) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554777) (lf 990899676335603748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 9150593980134220103758) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095471648) (lf 93462246801416) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 9003001993354556440618) (lf 1958111) (lf 1958111))) (node (node (lf 1843361) (lf 11543412780) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 972854491702034444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 9002677717688710758412) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 8560172059089269456956) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1098993765584617552) (lf 1597587)) (node (lf 59926403964965) (lf 864776895999770652) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 909834883244310596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 1098959680724140052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 8855301941074556616748) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733373595) (lf 118754504335448) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 134148203872292) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663780156267462668) (lf 1008923977362178134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 9150593984532266614870) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 134148203675656) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 9003056040948131495986) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973254153) (lf 1004418175557320724) (lf 5973254153) (lf 5973254153)) (node (lf 7315742763) (lf 891789696731381772) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 9002983988851651575868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 107762072780933) (lf 3219847) (lf 1044950569519480914) (lf 107762072780933)) (node (lf 11611226252) (lf 6420241649148895789096) (lf 11611226252) (lf 11611226252)) (node (lf 48933972254741) (lf 108864469598278) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 972868784883023908) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046450943836164) (lf 1135014319756378152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 7896134305132256542774) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 882782497342062600) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 91264834273318) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 1135043458626453624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 105014500835336) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1044942872669356040) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 1098986069003108408) (lf 3293449) (lf 3293449))) (node (node (lf 22542605918217) (lf 12885590080) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 122608834625572) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 1098955282677628940) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260747) (lf 945863679390908484) (lf 3260747) (lf 3260747)))) (node (node (node (lf 5033517067) (lf 11275624488) (lf 5033517067) (lf 5033517067)) (node (lf 3154485289) (lf 9297978760649094119464) (lf 3154485289) (lf 3154485289)) (node (lf 118211661586583) (lf 122609103142986) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 120952453529636) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 981891932828155950) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 9298140903429819285568) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 91262015537160) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 882798990016839722) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 95668786282536) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 118753631862792) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 7248412680) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 972892974139195448) (lf 3490079) (lf 3490079))) (node (node (lf 1384614) (lf 16643981396) (lf 1384614) (lf 1384614)) (node (lf 61028197556295) (lf 882796792805621798) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 882786895388934164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 1044942872938086468) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 972888576092667978) (lf 1138821)) (node (lf 6862972516324592599178) (lf 7084306414808068325404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 63228026200147) (lf 122608700391480) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896691) (lf 891794095449096212) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 14631329882) (lf 11610988677) (lf 11610988677)) (node (lf 102816619585683) (lf 7084333445201925619756) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885015) (lf 1004421478253002834) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 108857020432420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696767532) (lf 1008923970718318676) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1013431976714764448) (lf 93465736462344) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067577) (lf 846774591849726002) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 131952938975276) (lf 352291) (lf 352291)) (node (lf 7047012421) (lf 122605478903828) (lf 7047012421) (lf 7047012421)) (node (lf 136904835899561) (lf 882782497342259212) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195187) (lf 7969885255928744820796) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1098997064119550032) (lf 1409359877)) (node (lf 3020201997) (lf 9298023790048298139676) (lf 3020201997) (lf 3020201997)) (node (lf 64327403610195) (lf 122608700489796) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306045013) (lf 9002956945263654748180) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1008900880974118956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1044956066809110620) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 1044953867785797668) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 1008926174237950042) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091053) (lf 9298240000213807661152) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 103359462211592) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 972880879511109688) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005338443943) (lf 113261912113206) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094281) (lf 1044916484390510612) (lf 7047094281) (lf 7047094281)) (node (lf 16040943787) (lf 846753701128798220) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 9003056046445689634876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 1044956067077619804) (lf 4765048839)) (node (lf 1433647) (lf 7600833269868454576168) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 972886377539240006) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 846770192460890148) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 878301994438541356) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 990868890009567240) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 7969876236634862157862) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270359) (lf 100066027552796) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 107764957872136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 945864778902454280) (lf 7852564517) (lf 7852564517)) (node (lf 3260685) (lf 990900775847247928) (lf 3260685) (lf 3260685))) (node (node (lf 7046766631) (lf 131954281152576) (lf 7046766631) (lf 7046766631)) (node (lf 13624713357) (lf 14965932068) (lf 13624713357) (lf 13624713357)) (node (lf 7449927759) (lf 1098955282677858316) (lf 7449927759) (lf 7449927759)) (node (lf 3457359) (lf 107759387934788) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 7583686697) (lf 8265006128515753967656) (lf 7583686697) (lf 7583686697)) (node (lf 9076798002144061472918) (lf 1044946171204460618) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393785) (lf 882808885621522468) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14563860629) (lf 927848737836482614) (lf 14563860629) (lf 14563860629)) (node (lf 7010609527555859234970) (lf 981897974504915022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 107756703219720) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 846770195682263082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 113260972589096) (lf 1564823) (lf 1564823)) (node (lf 15369543813) (lf 127550328922120) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 1044953867785797640) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 1044953867785797688) (lf 3260709) (lf 3260709))) (node (node (lf 15570641062) (lf 131955757547606) (lf 15570641062) (lf 15570641062)) (node (lf 100949364644899552838074382) (lf 990896932522786854) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 990873288056438804) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359067) (lf 7748542346939895201862) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1098989367538090058) (lf 1138823)) (node (lf 8633913991695749628042) (lf 9150341751067296202780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 882808887433527356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 909808493958610964) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 16107724912) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 7084369473998944649260) (lf 16443138197) (lf 16443138197)) (node (lf 51133398278219) (lf 1044957723190165586) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284696) (lf 108858899480612) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8043618171440365453450) (lf 117660831105108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 1117012562409111636) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 108856349229064) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 909824986633027634) (lf 8658034785) (lf 8658034785))) (node (node (lf 1466531) (lf 102266258800686) (lf 1466531) (lf 1466531)) (node (lf 5436399625) (lf 882786897200971796) (lf 5436399625) (lf 5436399625)) (node (lf 1080992019110461608) (lf 990868890009763852) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473719) (lf 909830484191166524) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 127550597431376) (lf 2483134469)) (node (lf 7315234829) (lf 1008892084881096732) (lf 7315234829) (lf 7315234829)) (node (lf 51132995624981) (lf 990899676537126980) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 9003001981259928535060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013756563) (lf 774711497837576227) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 8855446056262632734764) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 127550597431391) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 120953527566372) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 1117012567442522202) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 122610042732607) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1044938474622779400) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1098981670956531768) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1099000914557960212) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126030764498567338) (lf 891789697402585100) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260741) (lf 8117459212916736180292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 8855211866882985787432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106587207) (lf 1044943978019749958) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 93465736462372) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 94568939421740) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 8043744288718243676218) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492372788973043740) (lf 846758097832804360) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 990883183661285414) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778263) (lf 10469670940) (lf 778263) (lf 778263)) (node (lf 140750441922720) (lf 108858027065352) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443547845) (lf 108858899480584) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 111056043720760) (lf 3293461) (lf 3293461))) (node (node (lf 2751766537) (lf 123159127523406) (lf 2751766537) (lf 2751766537)) (node (lf 120959836651660) (lf 127556167467044) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 891794094777729044) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 945863681135755332) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624369291) (lf 13087719478) (lf 13624369291) (lf 13624369291)) (node (lf 7583834157) (lf 963862685006069800) (lf 7583834157) (lf 7583834157)) (node (lf 5973401685) (lf 118753631862864) (lf 5973401685) (lf 5973401685)) (node (lf 66527500640313) (lf 990895278289027108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118757994446996) (lf 1080971125167358006) (lf 118757994446996) (lf 118757994446996)) (node (lf 9224227823600260169882) (lf 8043744299713359953998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 118753161674760) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 9002893906963499352106) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 134148203995144) (lf 6912925767) (lf 6912925767)) (node (lf 15503777959) (lf 1098999263142838280) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 120953527566392) (lf 3211559) (lf 3211559))) (node (node (lf 90068884532267570048622626) (lf 131956025983066) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071978770998051014) (lf 882798991828877354) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991999184976) (lf 7231970434992514236436) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195229) (lf 972886377069412422) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 8560262136579375169606) (lf 286725)) (node (lf 129204361732267) (lf 138553498501216) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223439) (lf 1044928579018416170) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541480) (lf 7453367392674450538516) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887652997285959254020) (lf 13825761358) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 9150548923247225389096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 127550328922192) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445145505848) (lf 107757508788260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 981891933633462330) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 8265123242996786741326) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537232) (lf 91263223513096) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023663) (lf 990885382684540970) (lf 2023663) (lf 2023663))) (node (node (lf 12953329821) (lf 102266124582956) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442498) (lf 882782499154460684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032745) (lf 6936642381429482881036) (lf 8121032745) (lf 8121032745)) (node (lf 3359023) (lf 882808886426894396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3260781) (lf 990907372917112912) (lf 1335435)) (node (lf 7315234859) (lf 837755298235498524) (lf 7315234859) (lf 7315234859)) (node (lf 1089990970954113218) (lf 1044938474623066172) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 990873288056635412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 878296495806578716) (lf 13892968591) (lf 13892968591)) (node (lf 16376103060) (lf 864785692092792876) (lf 16376103060) (lf 16376103060)) (node (lf 138003542139091) (lf 1004423677678944344) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 120952453726244) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 138551552344148) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 9150566962934502342742) (lf 139100906021037) (lf 139100906021037)) (node (lf 106994141370981130044981282) (lf 120952453529608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 97863783284786) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348923200854310916) (lf 119858445107246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094341) (lf 81370236452884) (lf 7047094341) (lf 7047094341)) (node (lf 7449976939) (lf 765688909715030028) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 103361341423676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 9002984000946279481426) (lf 10000375941)) (node (lf 103915460059277) (lf 9298140883638609985564) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672078421) (lf 1098986069003329604) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980549875) (lf 846767993437601828) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891726479364) (lf 927848736896958504) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 8265006131814288850990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 76968229961736) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 801731998506172454) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730829) (lf 1135030264486920288) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 12818087944) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 945863679390810120) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 990899676335603768) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 107758515421220) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 990868890010124300) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375433) (lf 7748542345840383574084) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1006739467) (lf 138551552344099) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 6863008542915004121128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 1099000917913403462) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 108856349229092) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 1135001675037114412) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 1135012667535818816) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 990873288056143880) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606779068) (lf 7231925411090868355114) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564833) (lf 136349911810076) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 14965932040) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 118753162035208) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 127550328799288) (lf 3522845) (lf 3522845))) (node (node (lf 3825541129) (lf 14630469716) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 860280998456541222) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1098959680723779604) (lf 16040911055) (lf 16040911055)) (node (lf 3342675) (lf 9002983993249698086980) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 1044943972449714246) (lf 286739)) (node (lf 102816082649227) (lf 6346436651858344083484) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 97862910869554) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679251) (lf 8117450179329202356244) (lf 7852679251) (lf 7852679251))) (node (node (lf 11610988683) (lf 14362632278) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 9298239969427482083368) (lf 16308953267) (lf 16308953267)) (node (lf 12691900407449987498068) (lf 134148203872319) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775456473) (lf 107759387836452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550643867) (lf 113262784577614) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 9298167932724164952142) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471083827036192) (lf 882798990016725000) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 1044928579286925354) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 117659287601196) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1044912086343999500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 765688905285795852) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309873) (lf 882808888305942588) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 990910671452045392) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 8043645193033766928412) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 107757508788287) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 7969939277134040809492) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570453523) (lf 107212853379100) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 9150449846254446313516) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855819) (lf 122610042896472) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 972892974139195428) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 1080981571400237142) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115557073053) (lf 9298167937122211463254) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876163) (lf 882808885621522440) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 882808885621522488) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7046995977) (lf 1004421474092253204) (lf 7046995977) (lf 7046995977)) (node (lf 7449960523) (lf 76971183112204) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 8560280145480326545468) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1098993765584830546) (lf 1105927)) (node (lf 103365704237196) (lf 6715389554328785485864) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327403610133) (lf 108858027147334) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 990883183660941348) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243039678521843716) (lf 783720904101576748) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 66524816023593) (lf 8265069186607118663734) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 891789696731021320) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 990883183661088806) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 92369446043676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575929) (lf 12818251784) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 107759387836424) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 108857020432440) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241189) (lf 117660629778496) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 122609103093796) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 972854492574449676) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 972885277557784644) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597722763) (lf 13087604776) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 7084387486198430908456) (lf 4362461229) (lf 4362461229)) (node (lf 9076798002144061571270) (lf 972888576562495562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 127550328602660) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 9298167925027583557696) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 93461307228168) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 93463857528874) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 100066832859176) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 122610042732552) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 134148203872264) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 990907372917112888) (lf 3178789) (lf 3178789))) (node (node (lf 15570641062) (lf 16912449620) (lf 15570641062) (lf 15570641062)) (node (lf 100949364644900102929465414) (lf 909832139229970470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 81369229623316) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 9003056050843736145988) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 990902974870585418) (lf 1204357)) (node (lf 8633913991695816810658) (lf 756690504942682140) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618214931) (lf 108858027065400) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 7748524305053594992660) (lf 16846332147) (lf 16846332147))) (node (node (lf 11611119757) (lf 15033720928) (lf 11611119757) (lf 11611119757)) (node (lf 8929061901273685835922) (lf 8264925065921484406828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950553) (lf 990907373118521426) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185305) (lf 945864778902454308) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227884572) (lf 1117010363385823316) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 9445746397716005191840) (lf 1098976173398310920) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 882803388868755506) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 136350985551916) (lf 417827) (lf 417827)) (node (lf 4765294601) (lf 860278798225293332) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803241) (lf 891789696731217932) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 8560181066288524214332) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 1044956066809086032) (lf 2483101701)) (node (lf 7315234853) (lf 7896134290838605381660) (lf 7315234853) (lf 7315234853)) (node (lf 48933972369429) (lf 945863680263340100) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389332) (lf 8117540251321749930004) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1080958476085788716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 122610311331932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 118754504278052) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 1008926176385433690) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 9298276037806919712880) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 945859281344233480) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 990895278289027128) (lf 17248952513) (lf 17248952513))) (node (node (lf 100616656707719) (lf 12214501430) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159817) (lf 122605479493652) (lf 7047159817) (lf 7047159817)) (node (lf 16846250187) (lf 846753703007846412) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 891820483728162884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 9003056064037875679324) (lf 11208351879)) (node (lf 3154468903) (lf 774711500521963560) (lf 3154468903) (lf 3154468903)) (node (lf 64327135043605) (lf 1004421477447696454) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 882798990016725028) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286293) (lf 837764099630121004) (lf 1286293) (lf 1286293)) (node (lf 33539064487979) (lf 8855301948771138011194) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 76973061799944) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 909818389563260966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 102265050841116) (lf 778273) (lf 778273)) (node (lf 106115624304800) (lf 107758515421192) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 972886377069330440) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 1044943972181000248) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174537) (lf 136352327729216) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722061) (lf 118753631862820) (lf 14832722061) (lf 14832722061)) (node (lf 7449927727) (lf 81367618846740) (lf 7449927727) (lf 7449927727)) (node (lf 3490127) (lf 1098986069003206724) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 8855301938875533361192) (lf 7583834159) (lf 7583834159)) (node (lf 9076798001593970114710) (lf 122609103372362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 891816085010481188) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563942549) (lf 963877534855512118) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029098) (lf 1008919572671791182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 108856349065224) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 882798990822244394) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 11274977320) (lf 1826967) (lf 1826967)) (node (lf 125357547602052) (lf 127558314950664) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 118754504278024) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 118754504278072) (lf 3309861) (lf 3309861))) (node (node (lf 1900713) (lf 136353804124246) (lf 1900713) (lf 1900713)) (node (lf 131405532717255) (lf 1004423674323501094) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 1044916484390191124) (lf 7584194665) (lf 7584194665)) (node (lf 3391835) (lf 909835983628353606) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 8117513259410799607882) (lf 1204359)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 1004410481660166204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 7748542319452104507412) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 16644333688) (lf 11745222795) (lf 11745222795)) (node (lf 16443220117) (lf 819749695819005996) (lf 16443220117) (lf 16443220117)) (node (lf 67626072694859) (lf 115455969452114) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531563521933528) (lf 1098987168514752548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1286173) (lf 123158389325908) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 1135026961187029076) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 111055640920072) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 945853783786258482) (lf 8658034753) (lf 8658034753))) (node (node (lf 10773096719422698307588) (lf 105564793733166) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047159879) (lf 1004410478975811604) (lf 7047159879) (lf 7047159879)) (node (lf 1117020816129425576) (lf 1044912086343516172) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178809) (lf 8560199080687033729084) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 1099005860212703312) (lf 4630618117)) (node (lf 33538124849165) (lf 1116978477548601372) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 1044942872669577284) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 1044916484659019796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161240211) (lf 774711505823563816) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 9150593961442522431532) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 1099005860212703327) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1098999263142838308) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 1135026965952036954) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 120959097626716) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 103361341259784) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 891820483057057848) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707362447522) (lf 131953610063926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519692063694914) (lf 105014500835364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 891789699281633292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 8560181070686570725444) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 9150359772062875484200) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1044943972181205062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 882803388063301668) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 107213927120940) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 9298167921729048674362) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 882786895388639240) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 1044926379995037734) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 117658213859356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 111057050353672) (lf 1597507) (lf 1597507)) (node (lf 134155989721284) (lf 1098987168514752520) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375389) (lf 972888576092618808) (lf 3375389) (lf 3375389))) (node (node (lf 7046766629) (lf 131955220676686) (lf 7046766629) (lf 7046766629)) (node (lf 13557596300) (lf 127550328922148) (lf 13557596300) (lf 13557596300)) (node (lf 16175194319) (lf 81369229459476) (lf 16175194319) (lf 16175194319)) (node (lf 3195219) (lf 9002956971651933814852) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (node (lf 7583834153) (lf 1008898681950863400) (lf 7583834153) (lf 7583834153)) (node (lf 66526426882133) (lf 122610042732624) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943320) (lf 1044938474622779428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14496743572) (lf 1135014320695902262) (lf 14496743572) (lf 14496743572)) (node (lf 1548349) (lf 8265105228598277226574) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 120952453365768) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 891806190077001770) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 136350717116456) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 134155384815624) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 127550597431304) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 1098999263142838328) (lf 3162411) (lf 3162411))) (node (node (lf 90068884478223274941366282) (lf 136354072559706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999912930287337614) (lf 891817740988891178) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 7453331363877431509012) (lf 140753663541480) (lf 140753663541480)) (node (lf 3244381) (lf 990900775847329862) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p27811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc216512389fa13fc21351218af615dc3884287832e0a1a88fc18501f144761b780b70855446e35a82f8a23344646f084391bc9446622984411d6105463948150a22f0dbc215474d900e1d3288ac0e70589444e1b58571071544467e18fcb07d23f5a887c1990ae606fa1acc34503160cb41ac42fb868e0bea886c5bb00fe086a134c34b04d1442e1a2818706ad442613291078bd217942a15105832a01a4100435d8e720d72881c7010dee1a82880c0e908e543fe01f90fd8a9e0dca3dfc8070f7d43ee0b0816b020143e605680410886427487bc75b019535f6403875c9ae335c422a843d1ae535c66b884431af943d629985350d8141ce2be9072a1e7122428550f18e72063c1ad50ef8e320d52876c06921a141fe2a6907ea1d7420c3b750e98bf23512873c5f91d0d439685b87270e21146e39c851aa1c701b40ff479390961e4a870c27504fe267a28dc4fb031e146a86ed0dd0aaa15447f850dd9d1e1534748410382063f542a99040820715342a78fd681ff03fc0b18102885f030421742b586820ad285cd0b903c2073476650cf884a2bd23c3c85d0f0d432e405876190a61d82861c0e9020142e667d8e4b03ae39a285bc6b10d5e150a0e0c199038141ce0cc9072a16b0d141ae44018a02029c20050b38f6620464098810a163011c058802ea15b039c0c581009edb1ab408582e29e270d1c35e81518bb61c420a7c14f02c205426f9c527219e172a412c457015603323e4c54b03491d263b88745909a1d223a0c5e10c090f3e2a290b31eea156c7358f45032201141e781a7217239aa39ec241034d0f3e8598f750ab23de43bb87450f7e1d0479a8df31e2618443b7873d0f921e4c2ad8f451eee42c46d883611cd601140c885450a6214bc296852b06e6430c1e7843f215a3db47af842d0b56126c1e2800d00da0a2477882d5048e086a3a0c7770e8a1efc3b98741104a42cc7ba855b1e8a0d8473580450ab23de47bb85450d9a09041b985cb215a16ac7af4df3a1663dd42ad8f450ab20d847bc90a1053237ca859cd251cd6079486e90b31ebe15147bb85ab046e068c3b98741104a42d42fb85c4a16b349473581e521ba151485a8f77046e068c3b987410ea642cc7af90b71ef21b2c7b990cb21bf01ac04146a383221dbc0d2469f8d461be434f50dd806e39aa86dc7290dc542ce69290b71ef215148598f451cd63ddc0f283d307aa3dcc6d88f630d96090c2fa81a321b3172486bd0bb0ee543562e185250c7d42b622b8451087e37cc7b98f6d016e42b2869c6cb0b9543460198082a15b14bc296843f2159433e411884b102d42a68548772a19b1b2c22a863ea1970f646d850af832200f485750c98486431e2fa90c58b56171a861c36121420dcc6f9843f016e3db2860c6cd0b9142fe04c8131027205ea85ec7bb217720f441250b9846e3dda85bc55d216b3d14859c3a71ec51d0e3a188370c7d42c67358243007a3de40c88545034e0d842a2852f0a5a1dbc3bb873d0e8a1f243df83732142114421f8df31ee63db405b842d093612947af806b0b560f12857c243034d429e33880f305850f3e8538f5f00fe01d47788db1079e08c47bb43cfa14e3d7c1e787bb0e821d4c03a8db1215e019404150a7a15e151485387bf0e8a1ddc85850af80723492853c3610a8a14a40328029003a42bc7bc85591eee3dd473585ab072a429c7a9838b07ce0f0c3e4873d0ede208c0d185850b8d42be1b0854506e610fc7b690b3215e3d4a859c0290a5a0094216849b06c215142948065003a0e2c1f383c10f921cf43b790b19cd63ddc0c890a7034d42be1c88f62879f0d842a2852d0052009403a8db1007e0dcc1e78f53072a3dd42ac8f7908a210fc7b990ad9eda129421643cf8a5a14a40148025003a0e2c1e78f63085a0e9c7b68f75087e15647bc50ab8f92212c3dc50a98e82209485250a7845a090c77880731b6142962fb85c6a1471f24425876ea143154c021845706e5427e22180ad019942762aa81a6a13719c407984728eb71dd4416875aa1331f24425874ea12f1a2c3488710a12b048c04450938bbe1812848c16502c609a438382c4a11f1784134508d8d0e1e6c42e883ea117422c11b823519ad422e663823d1a05422603980988c1313ec28d45cd8d1e1a5c38845c98b9a14742e446038c061bec30446eb8b56172a003c007000a4222058c0b3016205ea200c5eb0801099e1a582668dd31ba437b86eaa1131844143508781ce03e283dc50108011dfe83d877ea10b212c3e447c38e7a1f0a841c84b0efd420600380030b5a07fa83fc6cd0b952086074817a8fc71e7c16947958e861f8a39fc73f10411df63be884d0f291e0e3e78782a0fb1f2483dc84b1045098e1a582628f9f1d143e7477b90961dea1bbc36906ed1e0641e8780a0f303b4078802e81d703bc075802ea0ef0394071802e86b70d141ad50758d66044425d507380be070a838c4fd078e100275bc7a310ba213a6d3c237046a08846d34d9b9d6e08f46cd49e593da27a424189e49f0317ec2fc8f80a0df066401185370389068e0c881a2a0db1bfc37b810f05f141ae4429065a0ca2272834c2771339419e2fc85fb1f65419613b8878a0c71bfc37e906180ae016c0bd4d8384ee26b2662d05f198a00cc01b8d82998b417c66c803d1989417e01a803b0082331a82ec18306a9) (ReplayFast.packedGroup 6 0x1aac17251b18aba0dda410c4ff104143ce39a90f2a35f1cdc30340d5906e1ec2068c0d501a200ba8d6c81d23571fbc23051a98926430a8d3c11122fd469613182690bca086a8d1c7790f8146860b980f8a33f03ac162519d813a0fca8cdc6bf097d4666240837b0cbe038423045d78d56041c19f84d30e2e0604279880910161e8c3b0883705ca0b8c094812b0dae1b5486980690b5a184405585c71046420c3c9881703fe0a1c32e85d71035465e07382c2a32b080c13351938fea1d7a42cc11b09791d9e3b38858a323090c6d244a38216128a8c7c21d049946360fc824ca317173c30250fda1fa14328c4c5730381461e2748518a1e706248795185822212f28c1c4431f99460635484a2a2ff0f1c25e517d8aa2090c857917ba1ae172a8bcc3c7080145de08d86bf097945d6865812aa2e742cc28651718ab2167a8b4c1070255456e08486a9082612828a7c5e104cd451e2f58266a287156c2b8859ea26f1e543de512d8fba45a288ac6a9094144260b98100a1fb1b5c87cc83710150d761a2835ca1e713ac28c50ef831642d20afc15f103d43b638b84d30a15438e2f082648f531ea440a50d38daa153436b50cd833244b285fc047217d1e160ca8784a13b195c8a3509586924452848c34b221141760cc915a90cb122489b48638e3a43ca430c03b2129217e2a690cc90bb1534869485384f2453a428c4f5228505463588150909b0cf4877484b832243e2422c36121f920f62d890e2906308c487648258e6e1812409c1672121201e020909c8f9306443e447f9808620920cfc191033d07f60ca81fc8403065410041ff832a07fa286c4f30a190ade1a082b6835f064c0d741ad832606b21e1c36507850ae61a082b885c30cfc170425d868609720d2c191034906860c881a0834f06440d34289832e0a223dbc33d20b90d5619e835486e70d841b9441d86ce10721c0c363070110661b3841888430d9c210441b86ce106a251c4f509450fc627c83f08f6b1edc3da47a98f6e1ea20afc81302bd1d9640987648faf204c3eb47ad90261fe2008c7ad00211e463d687908ef31eb43bc47598f5a1d623ccc7ad0f31200e40388028fb7201c3ed4757900e1d5a3f2c8070fc920be418882e8fab20c43ea478990621e223f4c8450fd11fbe42287ee906f214c42847f790a61fda3d2c8530f49206e42e881a8e8f21743a347f590ba1fd23f5c85d0fd51e8e42e87a28f3721743cd482d905a20da400c82d10011eae41687aa8f4320b43d047ff907a1ffa3e5c83d0f951e3641e878c8ea720f43a947f3909a1fca3ecc84d0fb11e2e426878a902f212c40b473b90961cea3eec84b0fb91bd643186f490b7217c37a481f90ca1bd240ec8610de9206e42d86f48a4f206c29348199032149a40bc8170a4d1db640f85268ed72074293415f8eda057a3b4c76b02bd1d1e3b4815e80231d1c008473b8e76004239ec1910a9a1cf2171c33f05c50b9619f82e4894313d4250445f89ee117a230c4f708c10fd627c83f487df13e41f743f389f20fca1e0c36507810f161b283c4877f0d941df441f86ce107a285c4f30a15141e27985068a1313cc2845151830645428a0c34722810d760c7835ca20313fc880512b833644aa88dc347223544961b79124a2df156c747442f8c4a10ba850c361214142be2a890ae9edb0cfc7b6508f8696423a8b6c55b06ed41d6273907484cb0d2c132426b869609aa202c501080908560cd82148433066c10c42178336085a25bc4fd096d0f461b683d087ff14041ff43fd8a020ff2201c50108050b061a482c0858b0d2416242c786920b1a213c36f084d0bf61a382fc85ef0d1c17b42f5868e0bd20e1c199038506fe0cc81be838b06640e2421b8336086a214c36f08510e361b5838c88ef13fc23b447589fe11d2239c4ff08e50afe1a482be85870d241614297833a0a5a10ec19b04390e2e1b5838a870f0dac1c3438986d60e22216c36f085911be27f846e88e313fc2384357868a0d5a28bc4fb0a2d45ae2ef9070897f13f425f44bb89fa12ea25cc4fd097112f627e84bc8a2b13ec28a451389f6144a28cc4fb0a310e3e1b5838ea2470dbc891510d8336443284dc4ff2135429e1a490a6a2d320d431e475d900e1d7406547f190261fc28b1d1630c79459e2f08600a2cb043c0a451638f7e20e28b0c18706b5457e0c5835aa2bb35f441c515b80ae455c0e0457b8af615cc34d438f80be15f41c75159833a1ad43578296a2af028c04f802ea2ab14dc01181c0a2a70d2433380e70585454627987250a15453e13d89d49c5f38bc21a844f0896382a717ce2f088610fc7064e2f9c5e115c7ec442b86de10aa8a6c17f0606452e0838128a293110c7ed51478e3a13dc8a184130fea1fdc42e885310121fb4879815508bd1d9e3db8766a28b25ac13e897ca287042c35684130941450635a82f6a23344647448ddb087a3a32287c4f30a1d44fe27f84fb093144f62b9859ea27717742ed8542a2730d2407382bea26f060426884f30e3a43cc33f9135901a210e4228842a26713cc0c084d10a1544c671e8feb0882412a215c62508550436086808b029144be39486e488570304215512d8e5205448908542a2570db42dd854285f30d1c17c512982c205ac07c47858b5a01a429381ff103e1eb43c2512782d205dc07c414da23e06140b5814ca24b)) (q (ReplayFast.packedGroup 6 0x1b2c2e4882b25831de485752bf847e069a95ec24d04a60c7c10e52bb822212fa1e1c06b0b560f0a882c5ad0462441295cc7010df24ade32786e4a43719c490d52b5807a00dc66642098412045c17a52b3815e0a2495481a6a563129489252af8eee1efc956c0450aae0dca3fcc2890ff20c2c31f52ab86aa49dc34152a98f261dba8bdd17b03491d8e4218762a54b02bc95252a78aae2efe0228bbea54b184c20f52a385560b4a950c00d05112efe5df81a6a52316b42e552778f6a2122854c28919171e643b64b4783a62d1a630c52b0a76194262ec0ab008649da569c30b15a5313641a8638989716b42e34c3186e642f42e34c01977e068a5ffc443015a43da028c05100c52fd614d824a97970d1c1a58bfa969f2d340e581cd169d2efe948877696e7090c0d14b5580d612741e24b4d96e62f2c5aa8b4d177e30c46258bf5046e300462685ad07362ffa626cb550bea2f2c2a58c84980330c46258bf5180216b462e4c4b97962d542a58b4d177e31846268c4b0bea16ac642821f045a2e0c5ff4c85834231a686b85c698c32d541cd8bcb169a31a42d58c5d043e08b45c18c0098bb2d545e5854b21520682618cb5503be2f2a5eec1df03452dce5a68b55177e31841cd8c8a96ab2d545a68bbf18ba2dcc1ce8c8497a307740d14bcb96aa2f745a68bbf17960e6c5e8474f8e9e42141e14c298c32445a5adc55906ed2d565a68bbf254630a45ad8b5498534a8c5a68bbf25422d345df8c29073a30c2951c349169a0d2c2b981c5002645b25b1c6d117d12d6e5ad839116c54a861cb83a918994a7e29d821ca53b1a542cc52938e9a018a5c1c34706920d2c10b8b8304294a0e05a8296a4e3129421351c38c3244722c4d1c30b11496610e824a97f701cc10e4bf980d2020a5fac34706962fc62dd807f04392fbe01b87c897d7496c42f4be78fe211825dfc34906962e5e2be805f03892e0e299801d03892d365df8b83006e2d325c1cbf917e22fac5df8bfb17060f545f78b9717d249641168be697d315440d390d70dd52e5e9418bf525262e5c3658be897f749c45df855125062fd49498b97048642bc3b990bb0b9621745f4c6d117d20a7c5fd5283a5062efc5f88beb07a60f645fc8bef170600f494dd0af253301ac93e4bf197e20ea45a6529780d64a3a94ac5f50b8d4a4e062927a8b6301b42d883c4a5231efc1b9528f8eee1d5c043528d8eea20b431c5283977e4a0c92cc21f177e49e492c528b8c321942944c04101954a1e0608625052d4a16040918ca50708845f35281809645b2938c5ad24e22f9a93fc19f24fb49bc041527b82ea059c07c5279868e0d2c9345277850e1d743cb515d8196457431e52758a8e4292939c069010d49c61a3834b0b4a16ac10e807f17dd49be3a98772a4db012c8d8526b81060024031526980e6085239fc7710e7e1dcc85d854b046e17dc2e385210b11499e02080cb0eb60692932c4632239498e23192618ae20e3292fc613015e107292ec1a70c7a496e4168774a4b32fe41218b82a4af012c1bb52558c2218f2929c6192249494619f86ab1035493e0cd819904c9493639b90eea4971cbc2cb86008c3f188c30f46d78d561b5a8f1c02f22ae478a924c041033d491e1338269040e06d42a152458cae121433f52438e6a1822920c16b097d0fc604e83f0a47f1be4383860080f301e403783dea47b062c1ab523b8e92069291cc11b0d7e12ea8fcc71723f148de398869ca46b06348c3c72b230d47be08386ab05c5063e0c791eea467197c07082b6a36b0c4c0fd91b4a463134c095522f8ef21db2916cd7f03ba3b02915c4d3150548a639990b4a44f489c0f581dd1cdd489e69481df19e148963d4850aa44703ac017828d058542c6039819b2161488683b80f8a43f13342658b22a43b060408484c722eb45d42854d9f847a08dc6cf4d91847a08dc6c84db39b6608d47384dcf9d8208d46e94d9b9b3608dc11a8dcea43703cc23b52198cae1a0a05fc0bf017605ea90bc23d1d7948568cb80e7053203f2909c32b2215484608783210291483e1a3810f02f5483608782faa41704441e684bca4131bdc30252078e42170435484c50dad48162f580a7080547c607091f08b47281420389e08b43168429485a2a407028c0dd8268a3e717ac8f942c784c605cc16352018b72086a8ffc6a90dad47a68f481288fab1f5440751fd81e611d28fdc0e908e947e628590f90da943f638b90fca3ef455c13451f586de0db425c51f3814e09a28f8c65f056947b6200910d228d46ae1e391ec8fa746ac3e951ef8e7214628f6c6f70df612f48f5c16d20f5477e85a86f90df6477a8f4c7650f4d479e0239088a3cb011c04c5193a32604aa8f1c20504cd47860b684bca3bb06c413282630e0e47728efc1b104d247760b982c4a3b715f402f838ca36f0c6c8db5147814e451a3e0c0830eb21f020fac57f03e9476687c850aa2ff1acc8bf51d782360be28eac7ef1019474e39a8740a3a31ca43a051b7a372080c1ad816102ca46da8e7c0e908ed46ce083830b2365473637c87010dcd472e3ac882aa39319a438843f18bb20fc230fc61f0e21471e0c391c58e6e0d6a8e1c73f0ee147063d988110a1d46fe01f8086a37b041c181812a8baf0c2c2eb51bb89a61c5c28651b984061bdc37d82fb02da46528dbd1950e060bea8dac1072367) (ReplayFast.packedGroup 6 0x43262a890c8a13b075c02848638e2a218a6e7c03301111cfe0ef873e9b3f367c6e74bdb830248c2241c48321392f3e5ed8bce978706045e14b73807a2dca8adc041034944d60c892c4a25b00fc1b950ff8a9e1baa875c4c7243d431e0c580f8a14b132c8ad4caf846232ba5fbc0ef17ed41d602292b49ab70c2c8f74d5789ca482a660c181237532ee271917e91b706348d4483d89ca469a1b0c36121fd06560ca883c900f064440347b78e4a1eda1acc72d06b1231627e9074917f23141378273117d2316462826d11b532de436826d10e12efe2ab8453177d32ce91381db03d23402657c0690b5a07fa653c67123f9328e2b6856f0e2132660e592a290c712244314c958cb20ad263bc07300de099a639c50d0faa0fca638c1890a2931b629b852f0b31318e02e838898b7316c1d4839d1f75316e6ab83911a91277e0b58163029527764ef89dd0812280a620c5b307a1277e206840713bd30262ba838a980b01640bd4bf7836e0b125f7c1e7244d2f565f78bf717b60e8c5ea4bf797de2f3c6a2839b1a992fbe5fb8bdb17de2f525fbcbcf1a852fbe5ed83b51f6d2f8e754839d1d352f565ea8fd297b70ea45ed4bdd97ba0e541c8903e97bb40441d39004835b15a40d64bdb875e0e5c8004bd5876a0e747df4bcf979e35ac1ca8d52979f0e9c1c88d5a9787131c2854b3d89062cf25dec7ff0fc12cb627984f716592ede2f185429767137c1e38ba9a35614640b08165097a1c0c83d4ba58c3619425d1c07304352e6639990ee96f706040944b61830204aa5aac17f23792d1613e8992967b1c7490c4b318c220a1a590c14100e6091c8f24b1d815a499a008d25700212c6e38e921c962f064440390eb10792af61c48abb80260dda51fc75b251127f62bf8600818f1ddc6be80c6927705048f24923888618f2418c26703891da63b48460819702b422180ca8f9f496c0d2476da176170a364c43f18a51a6627f8501070d18de0f28bee8a8f01cc10c400f8d3218dc0078af925be2f0c2d682310a8e2f5494a88290eae20c45a5469995f21a6400746c78c1e18f234cd2d718c60e8c5bd463795f21b1c3b990bb046a152c00792df0c6e2e6434c8bb68c6f4b7c040824d0e1a1bf43008af90d8e1dcc85d87770eae08d401e854b0c6e1b245fc8c088d9313ec27e85f7214a172455e8abb0b5a131460246998b5a429231bc70d0dfa180457c92cf07a6105c34c8c38801f2be40078637007a08d436387770eae1b2486f8c768d932be42a5803d046a1b1c36485ab00d61db2363c03d0a9608d45ee46378d8e18da34ccc350bf61a62363c03316951a6627f84fd0d8d18de5f1823d179e2be45ea86990c6d1db627d84fd0eee1dcc3ab90bb010e172c3b5c11f0d8613ba364caf916c20ed463646c793d627f420989f48d3301ac2a390c72396434231bc54716c22d9c86388290eae437a2b2c54b0345105e1d783a716cd004620b8af8801f2be458d801117662e940078b9f075e2d122b1c5631639003e5de800f15f1158e59084c7147d003e2a49123175a183c21d85631746159c007456389fe14041c38561001f003c2d58bb6882f2ea41da8b4480232c6c0088565082e316c9678af90dfa1c2434c8563259e18dc24e83b716d518de27d84ff09fa2cc42408b268ac713c427e8b3d1966325424e893b0d8e158a20bc011163615949678637082d1b1e2d58cae882f13ec27f84fd0d8e32cc6518431082d1b1e57c87050dfa13f433b8c950876127437192e5195d18de339913e8acb2be42b28c5b18e115961db8b60801f12741b28b550f9a1f3c3ca876b001e107a2b1c43b093a183c2a4836516aa1f343e7882d0f2a1dac31b8419083e158c2b285670d8e1b2406f91ac88bb10ec307912d16ed105e24e8b1909062c4a008cb1b002200f45ed401199764b3c64c860f15f22fdc2a48c7300d60d9437e84ff0e1213f465b85ab18b61a6465384350cee2c5c58e8923082e11743b68c410021316e37e870925c12fde27f85010ad2159c5fb838f18b531066608c5a96372be4620926d1635330602784ff0a020e22620d2cd17662e945d68c41176e151c2d58b55210a208c8524cab8a96327601e81a69913078c3e44c41846a2e525bbc49d25492c6e04083e2903b19fc421881c960344d434347698fde1da257ccc8915f22ddc6204af9a24632745808b1b082613ec4f4870d0dfa17fc6449123193a2c0458d841315f2102c4f54af98a02103457c4b1ba24632749718cc10dfa1c2458d843525c232aa58dc50109fa2bd427d8b190e1a1bf464485ff16354b963658b1ea24713fc27e84292246005c2968376a5c749b48934b1b88162c6a970c69b227d2dde1d48b76964713ec27e8a41163e131c59152df89fa140496ec07f0b760f4296dc6e109dd4b6600e8098885f13fc27e842ea5af13fc27e8501070e0e24299801d07a130060228c00a5ab0b0c162828f165706e42a14b018e1a1bf464485ff160213ec27f850115fe10245954b01881a13fc280840716014b4e27d84ff25a21214246848b16294b466558b6f076a31fa967c4ff09fa4b2a966c61922454b2e05b8428885f0dbc2174a3b898a28ea964c5ab1863153c618486389e6133c3198863226a1a0a963c32322354b161218806a537090c94d47e58fa242143bc88230346171c0e385ef0b391e5e3f28796a587))) (q (q (ReplayFast.packedGroup 6 0xa9406e80e3050a0ae414b879d05aa20bc0fe85ad0bf94c0e06b91e4a60310244c552fd90b217ac12a81c702c605940fb81ed0ab2156c13081b1036630240c6818513ba4bf477f52ff9e8234841cb8f4ea5fb14b42a2870f0e1a06843b7877721061efc97d90bf01320a9400b829705aa07f42d690411c5642847ea52fb832a019403a81ff0b5a406a77fcef71dfe0e5c68952f98632085a97bc17f06222132317c62f102d29765318a4d14b94bd601e926f17f14bce01e808524df49bc0d15009a01235dc6ae83931a9d40268048fc107423f92804c397075a4022974c3971e0104be5cc85a0825b04b40a9812ea5cf01040d152c5846642e611b82351b6d39c66d08e638df643ba72fc457254d09d695b8275132936864298e71132933be29585290bda31761c580a304c529ae13e89d694370b9c15240899436022437d90ef10a64b5c0f682611b1d022650d80890a5636841ae8a6b03da07dc2ad92e713ba17ac2a38cee94d729ac2ad85590df642d495b85eb02ca0d742958e5f04c6398c5d1804705ce27747348ead1d0e392c6ef8e6108ae0aac3088c5c9cbf4adc2f5835d0a5627749734a6b8df642d41ae852b14aa4adc2f589dd25ce39a467d8ea925ca4ba44098e631c9642e41d782e714d601241558e5e9b43286c6d081ed03ee156c29592e725ae0984677ccef07524b1296bd2d704fa09c44cf4f819f023da42fb8f6699db016c0e141d183ce07446764da190a6286a6c7cd8f1b414b169628e8ea3df01c48f752f19d1e08f46ca52df847a3a7295bd2df04e209ec4b64853a56e214c13e8972a5df3aac11e8d98a58b089c72b4a6594ca4b141d983a519e94b1674383ad19f5299667e8ea507523a2a531ca6504fa09c413d8a6294ef046c17e4a65a58a29dc1378a64a5db017c0e052eb99da07546804e4d99fa074c7264da19cba08946d052e99d564b9411e8ba31b313a0e04f8e8299df340c1138cee9b1f08f41138d8ea5cf3aac972823d04c2151c6cc52e59d56089c72c521fa43e0d526eeccfb1bba3a1a90fd2770d0d396e90f82271cb639641da8ceea5c3196443151c182da470413152df92fa09b44d552d980ba11ac1c652d793aa09bc4d552c584f209b456452b790a625f295ac5f71fa938fe71f92b495831c0c37d8ac09c7f17ec2fc8e3ea56b38ac2fb8e289437286c4ca52b38df61c1c326869a996733c473283a91cd12fbe5f78cb2a547004c96c523189821b8a52cce6514b233c28f7c137013109d64b582751305295652a91ef1d81439e873923119ea0e4c67b523187420eb47424ab183062ac290fcec1151e340a50dc6fb21de286a74bc29b05852aa624991fa9437286c0fb855b155221640f6855b0bd606cc8898e96a3fb48c468250e799fa3a2c1cb8e989d2f17e467d90e71bbb0e5c74a4aa99d1e2a9668183a91d5529661cb8e6694ab17e42fb8ea8943729342f58a5504fe2a9452c8a1b0b0616845544a55949a17ac52a8a59143616842c08aa988123aa252cca4d0bd614b429486fb0e0e193434e869b0ab612541c38a591d3e3a145548a5704fe2a9a554c457087e377488e8e9694b3296413f8aa506f62aa252cca5914a90ade01a8cf482ab20fc424879b0f6a0adc0aa8354a3830bb403d91a494b30dec52c514583064a52859c18125293a0e03982629cc7059409f908904c52b0e1bd8460949b2b0c13b827f14992b0e529827515292b0627486e2956f454485987b695631c948e087b694372abc13f8a5e90b3260c13b89888113216450d8089047639fc11d855b1cea39e41d48cf281131bec42c8a1b22be1c0c0448aad15620d3c73785590dca47f47394ab18df61c0c73f85590dca3a0c5618ab114ba16545608633156d2ac673181e719e5022637d915f0e0617e48a280890ab21b9490f8ab1069e39a294ac48d1602143a90fc5590bf2487a92dc1b12129491e1d48eaca4630e5c74f52278cb21a1a044c5f91d51021604480030109487e3668eaca28b17e473c4e71931209fc4b54a89821e0be250dc8590a561c0c37d8e81228a1b948af8ec11ce20d3c50d85951512088c11c8e5d00e60864729c26103d92a267628ab1155e18cc5534a1b90b23a048a28e71069e1bec8af87030dca487c1118e5d1512394c0e88a1b14ed487e738834f0df6457c52981e71a0545162ac8ec094371bec13d91451435203e407882f0bf92166295857f243e489c11d822704723954039821904c207bc42c8e78a44f17dc2bf81f7246215fc9138a5ca46315fc0f481f714b9487e37d915f0afe14ac90f8e81047239c411181e9069e3974039821904c207bc8f78a76a43f1bec8af8e811ce20d3c55691ef8bf63aaa723c2610bd9216629591ef1c8e08e41ec83d510b147be2fd8a5d03d633ca723c3a71ce9364e30880ab05112a3e1d18e9c84732a3c11d82391b412a3e6c9823d1d012a26295852923dd286e4c08313129d216638186fb0dce39f474085f7044e39540398ba30432098472381d5228a2a3c50d84cd10b22a22066c0cd001a021a90ec0ab1661482e7eb83af1add4826904823b0472372a904cdb5047a3e9a8fec6cd158547be13081c1003a08628f1c951130e0c2c4cc51bd9d5608ec73c51bb8e061bec95b5145a28a45844b94c858aa232128d6c613256546a692791e2a34f441c923517f8e0648223c2c2310f09) (ReplayFast.packedGroup 6 0x7d442c87d711b3165c0fb47d791c207d45cc826c8f671f5c3d947d5880e0dec3ea850e91af15b42ce47d58faa46721f9c09d080e0fca0fac997168a07d246ac65917ce4c9a0fac8d703ea23542ef898d11b623644c489850596239c31992351331236638386ed11b1239e4c4871f130a196434188470fe2262c561898e91bb2f7491d48d786ba07d246ac1f511c201441ae8a4d11a74cc40fb41f5932e2634245899310b2398c4c481f505961c1c46c86ed1309234606980f883eb2164731898d268207d2461d33f01fd218e06b8185210d07d602888e11312060c38e87030df6235c43188d503ea191c46187030df648c2461cab705fe1b920fac5dd0bb6238402888c303ea233e0cc81ec83eb234c38e88dd22762034837884303e9230e4618543117e233a461c8d104e6230a46ac5dd0bb6239c51284d1156e0bfc18188d51545235e028870701ce4ce437682c311ba44ec1458815114e235c3da83030f6d4d3e2118626a69b0774684485990b226520fac1f5264d4d2e0bf8311109a49dc5555349865643c2989c32311a923662ee85db00a24c4a46ac5db0e060a4c46a48d791ae236489d5345981211da8ebc4231189288e14991d691bb17742ed88dd227644cc4534a2185860b0407781c091d3043c190934490c723a44318659153a4b1451048e9954e4b1451148d5a68a0bdc08b821891a72354469913a91cf239c4748542a68f05841ad53458bb61c0c17c82fb033a0a4c10c802922751d9e26a8766a68707140f6534181ae03fc88f933f81d2126299ec10f06424cee14582f8a67306640ce82c0a66f4944355830b109e1b5299ac4f7214a1aa4999c7f710b54cc62b685988d0b1604342485991c21bec2f790ef10b12ede2f38bb691c317844708994a65f1bec996c18d0c1139c614982f895571c54319868291c3238455585e50bd201443839313092e191491b4b4589162632555c8e11ce217842f485eb00a21c1c2cc8aab1316265c2c0925b130a236c1c38989131e0b2c1bd8f56958703845614aab86ba238673188e1168a2aaa54bc4ef07c5238647084871319238602885e90bca4c4c2f58255152e39c437d8707265e060c531880d0fde4cc499688e1092a440430c869ca65b06c4996533184aa2a5c997818314c6203442187211ce21c1c4cb8581264e496c4c2532f9cc62622996c28f058103c6239846f01e20e2a8efc36f06d611ba471c19d06de18942a148e1931626148cc898e9027477c0d8881291bf2384471854291bb237446f85429ce31784738532b89261822994c28f05854c9e1659226a64b137c25b46ed851e465a344d07908e91a1634486ed0d094c4e43a88710a8531ce1bc8c7280a301446d380511cc6178413652e5a6264b92991c11102954c8618286ab07e318cc36a43bb90221f5c283913307e2130c4ac83bb04f2274298fc18112b14c7627184bc97cf211c1bd80e117cd4c6e38e90b2a633101c4c54b6196c21422076c47501da11ba98bc07704314c568188fcf072a3ff21f9c0e107e51d9e36a8767025147668ec86d6a627088411b8f0887e70dec32f83f29a17077c0e48d0aa6233d9c7a783951e812f765ee8fef07363f0a8c2c78b0ee139460f581d303ba39426d3c5930c05363e6d38d8e89cf274c13789a884f3139c8c2426da6224c4c13c826d133d4c4e4c4827313054c464b5896d04de25ca987c28b214d471e19591c6a61b40fc0ef8eaca34b038422f4e839d064692985c6fb0e0e1a6a984c99704f625fa983d0cb0a152d868658b60a60b0c6497ec29705494bee6e486791b994be66698dc9075e36e2407c40d101d4ba64d4827113254b5e38b84cf0a151f4e26f851287e71f4c1f952c589a60c4455b4859a5ae2162076c0ed08592a5e2068a970bd61024559523b97ba3f5a8b9c28b258d2ab655681eb03be33ea8b4c181060e45a2556cea903ba35aa54cc72522e61eda531c7210a1d203e2c0880e94bb4b5c42c8994949b29745318a4d155a09cc54c5221a476018a846c48d1563101c558480f891a203a83ac04506e53bee50d8ba2901f1c84407850e99df1b443668f7e988314c4297922087df15ac1c041fd84ae0652044cefb1ad901460448e7103fa14ac1f785eb00a2369c96b92f925890fbe0448e7103fa14ac29485ed188208dc6d3823507dd32be07982c49883022473881fd00a3265437d90ef00a120ce2068992905f0ea46bf45fd808a0692028c051046e369c11a92d707df422c13081f10ab636ec1d48dca80a30fbc2a281c703ee156c83a81a30eee1d342ca89970ab221642f5930104aa0f7c1f285fd211a33bc03f8c4109c626644c686331dc601446b745fd83461ddc3df876f210620bc6578dcd1b7218cc42243ef83ee15fc42c85eb2602173c2ca89970e3617f441987d70ab61e741ef837913160eec1f74dd39ba6335c1d18dbe83fb398c0fe482f8b5a20bc2e54cef99de3bfa846c5eb04c206cc6048efe8f3b1e746b650819ada40f477dc3a3200520be411882b21061de484081a283fb022473881fd25ae17ac110823703ee07b42ad82610366345477d8c0925d11e767ea8397200507f60fe89948573423491941fd90b217ac98082551ce2071c04485cf03ee07b42bf85590ab616540d48261036206cc4cb92fd130a302438d86591dfe14b42a281a10ede420c97d930301f2)) (q (ReplayFast.packedGroup 6 0x35c88f437d80a21c1c1be85930bb61a1c37680e7232e4d445fd824b06660cd414c80ff01f211e40be818d0e0e4ce489d931f114221ac38e8aa28d0f0df42ef859300a215b42bf87030d0e275c4d98883110a272c32c8ad72276256456089d90e2a1a9c46d89cf090a2b0c3f589cd107e18cc92246a78e2a48ec4e9818109a6142c4068843139a18cc33f468786fa177c2c980510ada15fc38186fb0d4e1c7c3438ac1066a44bc373824b0c5213040cd913b111221f44468659091619fc42388110fe24544561931f11b62242343c5df0bb6164c028856d0afe1c0c37d876911b60634304851908f21304407868711aa2164362853f0ca1235638f895b12aa23544af46878e3e0cf42ef87030b9e05fc1888687059621ec43e89b5137226dc89d84f90cae18cc99a933712cd203e38f89c313c623544fc47698bbe15fc040923b101e26c404b896312b61da44aa49b18bbe1c0c0bf831124ee0b2c43d887d136a26f489d840709a62c6c5b08967937646744d8480f940e270c4f18769880e196416591448d4f0cf42ef805101021c0c37d88a1135a278444f89c115ae13e404e913b12ce2b040bf89c9141a1c6418886a711b606344fb86090cbe0dec07084790ed11a9e502923114990df6028870720d64cc40288c730d8a15b42cc933f06f917b618f92fc86fb17b46c1857f0b9e4c4c1be89d5136627644ac83410cb21a9c0c686fb0b9e2ecc4e8860909264b1c99a89cc8d4f360c91286a723b11b1619980d7054d1a9e20684f303023304407880d1012210c230c81b0d8a19fa1bec56d0b32360c2bf80510b9e4b844df865905964a541be8479265d0df61658659067a4c4c2a29327079e211c41f84930fe21e6c96384f701c2117c230837d246647c4928881b06ce184c05781930d4d4a566c19313244a47640c192c5252a103404b8964a6a31c0c383831f17bb0a2c5ee82f895af1c0c56b53418cb20b2c73149c98212041c4e4533f866a46ea1f7c05507dd2b5e1998ad710b14cc699c808f012a3952983c9b3137f4c1c4df51458e3e4512859c71d080e42ca93bc17f258a398c32c89bc8d0f1c7c7fe92770d0d4c7e44b889922754c4e38f871b13a94c2644d827711054c1e13b899a90b30ccc42c824aa5c326bc13b8a0a90b3066c5fd88590a8527264e4919d13fd4b1e96389a4a3b3476450152c7939e09dc4fa523b891a122c4f45231940a121c4f652259b0648942468a02a44b12348ec4d839b06282290fc183263d1a1e34392270cae26e290cc40713c547664d4827713a5360e6c189d6a3af16b464251b5851e189a12ec09d04b92d860838b60a33b0c7c511518f86da0da41ef516989a64762104c31f05160822846c33304a541be03d8db29ffb1c7c1aa4ad594622b541858aee9e033e9c2fb8fa49deb3bd42fd85f71ad93bd66b585f91afd398e38f921e9cb7016c3c44e5597ee488a6d9c5b50439316e62d8d671f9e0e5c7fe4d159ace3f3c1d7903098e715649984af1802a463a576c575070d2b5e2da824a94672bc4519830b15ad28d651a84c715d92b0619a8647225d1a268ef868891d3066c12645ed8e1e1c0c38686fb19464cc429585ec8f131c3c381870d0df61e22038c07100de05ea028c05103ea1bec47485e121de214a543c049013125d64bd840712e9289602c838a91d3014437d90ef04d9234e2da821891a3396c11082371e1e3c041d18d1490cb2a2c2408a8690b701ec0bd4789a242071237ac4d1156d0eee83b88d1005d01461dd805111a50eee37d90ef03ea014438385e10bba176c1dd8b450dea4ce442d826f10f21e2242dc7072672176c2ee8051110a1e2637685428deb236c2f086fb21de177c37a826f0f121c7c4cd89a1134a19642428ac30fd620fc90c885b135e2aac4d1485b8c522b0237ac5e1133e063437d85cf068626cc4e78659246a14644ec90f309be1c544e68959266a27421ddc5e10df643bc0fa80510e1e1c0c38687070dea2d141dd909510ca21e442d48658e0e1c3c381870d04de221442dc6ed21990eee2ed85dd0bc2177c0fa8051077626a443c885b0f12268443b854326262674180908c90b71bec87783bb0bc2267a1ddc5db0bba178437d90ef03ea014413784e7110622144d985432626271432c85df139602742ee85db110a220c2a1871d09e60d0c38185cf0e0e123420383f3139e03a44e683bb103e1ab44e891d70846256423b818109a231ca3d2c2371de91bd62ed85dd0bc21bec87781f500a21c1c5a286f510f21e9437693390a851e960fa86fb21de17845a286f513521e943c4899e8f4b267c0c189af13364b844d147898596266a37ac5db0bba17840fa80510e0e09bc44284e713b2220c2a186ed13661bd443289588deb19642ef89cb013a1c7427985dd0bb6220c44285430686178438185cf144a23a44e281fb0d561bd442d87890f4a097417082e50556054c97089cc90cb19640fa826f13b2273431988651b2315fc3014be785164b1c5eec16b05850c4e26991b506261e9c11e876522d10c4e18991b51d6e1b5a5a2c9ad04de275a551c70726520b0c99c913b050a22944408d5b09a64892544c36f247224fa526c4d3260e2f6a512c30911c227124c7c2271ca9262e6c88db291cf1c0c37d86e491c30c8442cc29315111a9e35390a8858f066c0cc819d058d1f5e9848a0883eb) (ReplayFast.packedGroup 6 0xb54616910d17f901d6298852f09ea13dc84287dd16fa108461680a900ea00ba632cc7918ca30ec1d98b5698cb14b42948c6498f30ea41d2839116f22db4296852916922d740228bbb16d23196231838d188f007c88b4bbb89ea13dc21f860f177621125f2c6cb09ad2eee89b8418972301bc03a907a96fb13e427a85ab077d0f0603583c08fbf1f7c62383a916f91f7e9bf8bbb09f22df41da839d076600d465f8c651962156c2b88377002601241c68b9117ca118c65087df083610f465c83d3198631e4121935c8fbf156c1bb8be500922e4427c84f30fce1f7c3bc87d9081e17bc2ce81c716e6330a20dc4f509ee02b420d5385a10a1fea9c1c49315f94e0639a85128c27184c210537f96fa0ed41d48cbf2502311a9bec613050d0ce62768338a6f710e495353798b560f129abc49526ad2a66390850c8c93060c54c46438c8619245db53778692199c38853758bc2492a900c05f24014dce0c68514a6e316442c58542a0c341840e252018afa0e2a177c2ef24014dae2f0908f26d609929b7c5330a56167a92ec55524b947a608391e9236520962f08824a6db007404f81c3211d1876310861d0e213a2621d8e889d6310fc758536b813e086a9b4d1130ae2289402f908ea6cf15cc0e14eb79d6e0b929b2c7150d5646cc75b86d48c2f185c30a8710a6c71aa426486d2a6c31cbc3a044c78622131a9afc6630cc2150a91bc0e7031a199c8a980fd053a48da554c6711552468c657535da1be42641e1525b8cce496a9adc7270dc54d662e491cb01094d5e3328474a6ab01248b6427784ee25f29a9c5790e214d466518598a6934cc42d047698ed23d6a13bc97304ee25b20c4c0d7031131c68ed82690bd62bb228bc731092e145a0c4c18909d631c44ef80f884d7066413553358a520dda989c36d06d20f8a063c041018e0692638d31318e2125c046809321e6062406b9334a66f0db41b483daa6234c441fe533583ee3104998c1ed0ae61662997c5350b3131c62758c70a65311f4492531f8a6a2892989d0f3012e4d246d05311871a016483d433986721ba297ec7030dee180297ac33909da035c04b814ea4b3007492c52ef8b1a164c85b52ed831a125c58ec7310c11181e39786068e93155c2208b1c819f08d43a480628193033c00280c8a5d715c42ce52e1812e42fa919c1dd16e53dee2d5823724e93d5e2b6929c94270c145094aef865243c2575c36b1ef52b5650a8a79061629ba525c305149527e64fc8ad4946328c457784cd15d52b7e9888adf1e920e447ab509d806a4272241c4c30905391e2da8e4694471afc5114b738aa22dca376c66b0dd9238635c88e084f31acc13c4caf8ce232ba8d1c57d25d9355e35d8d568fcb15443f250a9832e42a23aec0ad0eb93dee2ba85429d9f468c8574e4f83b2078c72741cf9d9e3dec0e78e6c846315b42ad859c845708c49198dcb04563aaa96ac92f1272104c49052c7a58e3edc1cf8fd2a58f0eac1c99000a52b01ec17880bd023949fe1c983ab074a400293bc4d70fff1ffc3dd51f1a4ee47c46f35277887e115c6f0523ba0523fec1d18d64a46708c478452318aee06fa8c8c90b060622da56cca3906062b62432d1fb10c9391e2bb8e46846308c41169190846336641188e58a44b294c52f82cb149d29d67b18d25076a3dd2534ca7514d20b2c5454f7188a20dca6f2ceb11bca110c75f47498e92067a6f8cded1bf610fc6f84a9d859e0b3454e4e518a96416a685ce511a164baa0e0c577038135ce6b9845708823dc26b9cf4d08863d0a6a3cd4719be339421f8cea9a8f351c22b84411ae5351e6a884431a8d47c62208eb2a37720b48cec60f0c7d45167448ddb08863a42837c48509162472835d1cf093141a638186fb0dca46ec323913a90cb2194242848d1509414e7a08d21075e3d9a827d04f1a7a34bc1d38d34a09f3e341da83af1f0d3e367c683a91f49411613088d29ed741dc0804e5b9cb63f947f884351fb9396e72d84330896413a72dd053087e41126cacd95072e365a060c625018138c6034822b24fd369e0208cde96f7153c86e4b619a1a08b46784b2ba5de08dc6e5823525dd2c6e327855e95e3363c0fa48c3918603e256fd311074e0e6c79f4ad78e0e15d40788aec958738c421f8e0e898f04242638b7a9583192c34d4aa3878e0ffa517d33925a903ce99c80f3195e4ca45954a2984564bd2506c299009927e64fc8305062228a24fccadf060629224f0c203064e092a4e8c6a90212133425049c984060c7c12547a999821ea48d945ed8bda0a9a4e1c70f0e1a16d410e906f00ee05ea1bec37d00a21c3c3868253049a0c7c2da821d20de01dc4e1818d02f6039c72d81ec938701441be8253063e09344e185b515e22fc46d3837707bd270e1be805104a60c7c17f89bd211a1bec8778d8323b2203c90f89b90d56256c4dfc6330912133c8fc49b99372271a4dec33504a5015602a81ae93772fc412649b9a0d227124abc95712b20c2c4e24957860a0c444ab49b58bf617e482d49b1892603f24adc95b1399259e7b386771ed5257e7b190350cf240c24adc9eb04ee268a4aac31f05f523562628a2e90b3060c287437d86fa07da407d2e113b11fc63818ac1267e44ea3f5c27712a50306060842c8ed334b41cb8f4c8d8b3f5c80283971add0df602886fb06fa1a9e194915e8d0f)))) (q (q (q (ReplayFast.packedGroup 6 0x12fc0b6907b0e0e1bec58a86330d3a2cb2495c9ff09ee13cc5da892b125a148403a87df0e061adc1fe8571128a2c525dac9ff037211bc5da8707177b1c0c1fb924108e52ed64ff8bb502e641c25dac1b908de27fc2398701168741c459fc16d07f212fa237c47108de05cc3838402965f063492149ff973a06e43ef84f513fe144c3988b2e93ff2e740dc932d173a13a43ef84f50e6227fa597c72b13ff279c4ff863314012c461e48542928b326c21f8443176906e627981b916222e82255c3fd07fe1c1c0b98476837306e458884ab00ea13dc2798b43177a0dbc5ef8c17165e251459f4c17837212ac60b84e316a1305e5888bbd09ee13cc23189f297bf13dc279907b07fa05b42318cbb165d2ef625581b916222d0c25c84f309c6281a5d8c4b909ee13cc2718b2e96872c4427b84f313e62c445a187df0c6613cc24a8a04975313dc27989f296a30ff41ff870323c112e625b84b90e0647aa0dcc4f909e62c4427b8aff0fbe2d0c0dc8b0f0c66125458642798236466a0dccb110956148403a87df09c613cc27c82790d66245c27b8aff08f21bcc278815722ee12dc25e8465084605bc24a8b51161a0d645728ad92682398c56782cf195e29ec0dc90cd0b312dc627184b696872c4427989e8967f108c5db4b3997662c12588d2ed09261f7c58884df09ea13dc59384e9162618cc5944b118926302c2558ba909261f7c27c84f715e613e427b8b030c66319458246b78d6e1aec2a14afb8bbe41ea462c55508761b3c8ce44ab89f213dc4628c5f078e12ac57d8b0309e62bfc3ef8c65160a18cc5794afb89ee13cc27c92ed15fd231662f83c709561f7c27c88c5182e2ce42488c6515f62c4459f8451087611543658b4318852cfe46284f918be0f1c59c849115f6305c25584790fbe2ec45de8c59073a2dc259ccc17118a317c1e383cd095601d43ef84f909e213cc48a8b0d0d2e2bdc59c8b3f17be325c5d8c43f088630f49408bb097bf0db45ef4b3989f213cc62f83c7118a2c3457b8c170d2e24541e6836d00ea1f7c2788451087611545a18b39186e2f7e257842317bd305e4628c5f078e12ac29080750fbe2d4427c8491184e2bea462cc5f078e12ac29080750fbe23142498b5189f213cc6138af6918b01d41b68c5f079a13cc27c83c7092624545858673095614843ef8c75161e1acc1ac8ae5118a2d4486d85a096a313cc27c8915161603cc56782cb182e0e745a848c588f213e40ab84f308c6480491c88c5212a2b649a08ace98eb13cc1e384f90c662bda632c72b0d661b8a62fcc0718152eae62f8391187d2e8627a89fa96874a045a18bab073a118c5d04c27996a114422a8bb5987e495c5da4c238e6a30760c68518981713d427b89f0895713d427b84ab13e213e427b84f309be0f1c57f44ab8956301e2498b9d89ea13cc4fd483989262c62255c8390a4201d43ef84ab17392cee1d48b74895712ac252836d09f213c427984df09c60f1c48a8af7161e115c21f86331936327c59d8bab161a2c2c36686971846328c14c86270a852e7625584a510720db429080750fbe13e427884f307a6137c27183c7187e2ce461b8c43122a2bdc58784430d9a2c2c3198b9d183a2c3414c86970c4e2f7e6518542961715bc334854290730f3441c4b098e52181257ac3a916f120e63ef84f909ea13cc1e48b07092213a457a8b090c662c2a290c6a3107214843ef807507b20ddc1e980310096301c1da8b5f16862d241219299226920e63518c0b076a01d43ef883908aa2f7a41cc7df0a9214842fa86cb0fc22004401882710724352351c3a70d4530461cd8c2a98170ed45b84c07876a2d025efd25716852e3e40084d8970f01241bb47cd8e62144a20cc255172d01d63ef80750ab6106465e8521876a2de220cc55b170e1064210cca907662dd220cc55b170e2f7c296852b0a8a13e427b841907aa0f4c5c78cb5048600f40e686cb193642bc3b787770ee61f0c3ab880321761f842e584550a422ed4041926500120e0462f441998ea16ac5be87d10f9a42143bc87951002208c3f38c270832326c2108cb507c21b2c3f086eb08aa087c1168bb5180e44948bb8ba288430f648578b8e883313d427b860f0832108422180af176a0a646084b87876a2e1c2fa854516922d7c5be8bed210a1b2c4118b7121920f645a04bed8b562df483e85c297132df49c287e0970f0ec41da839b07aa2e1c2948b490a5a0f4c2fa8b8916d20f1c5f64b69870e2db42318b6897132e2462c824325852fb65b68b6908c6109a5decc9708c632925c3c3b5039a0f4c5b847e7848241fa03ac0750fbd0f0627c84f50781050e0a191e48fc313d42798be4883313d427b860f08311e661d483a716e91a8e1da8b5680eb31e403a8c2b073a2d5a0e6c4f509ee183c21d81cd177a10620e6c4f509e61b2c21d84d680eb31e46218bc718ca30dc3078075173a110c20d87e70fc21f743bc87cb106a44d45be885f170e302c616407598f2319461b8c43178e15145ab80370f322e1c03a805f17da0734351860f09ea13dc84287dd16fa1064616843b18170f5c61e4799806e183c27a84f7048642bc3b787770fba1d5c210800d010501d601b860f0a6214bc2a2804700ea1dbc3cc802f00e62ff411681a68f33183c27a84f7015202d42108c0b0fce1f843cc87cb034e0a245be821f045a) (ReplayFast.packedGroup 6 0x46639584e10a2503ce25d86f70a2503c608c87e481db03cc27b84f309f2035457f815b165a11a423c920101da28e41c184f5160e01d431486f302ae05743778af701e215fc34a8571161a166433f9095249a20fc5678ae50f360b2c9a08c95077e0bfc56c8285161e046c88d40f181e2056e06a80f307060ddc009838b0a6a444c604807513ba178c2ff40f3882213cc06a84f90706245c27b8aff00ea13c40ad8495161a19441ac8ae503720ddc0258049056a0b2c16788c3159e29ec0b389dd0ce2054407942b589e6035427c80ed1472055c23788490f6a3ff417f830d04a62aca0dcc4f909e6035403a80ed02b60e0c27b8aff092a19441ac8ae5161a11e427a8b070c521bcc0ab815d0dde06e42bf867f107e1e6c1fd8e6305fe2b6408d911b22e60a1415a8ace87f7035427c84f509e62c1c1c1891709ee2bfc16582cf159e29ec338842101e5056e30c86150c8a41aa076c0d509f213d42798b0709ca035427c84f509e62c1c1c180ed170e04441bb804b02b503b607683e482b706140a540ed81aa13e42798097156603b41ed823709ee13cc27c8aff122a13d458389171aae02340499079012e13c40ad86bf2472109457b83fb17b22f1c2298b9287f70d1c0498097011a4b840a09157262e48320adc4f909e62acc08f84f5221a2f645e38bc1045e2f140a08b9308a6010c26c87ff108903b657a8c4281ab12e43e980ed0d02129c23580d50df61bdc03a84f323560f1c41e86dd07fa41ec1fd865108da05b40b2873313d2281c27984a701da258c37b80750c521bc40ad81570dde1a8c062829d053e1d9c17c89f88d4712e407e4681897211ac07686fb0dee01d41e3907b07f605940b991c301f9178e39787290ca112e623580d501da1bec37b80750d2646ac1e386dd07fa41ec1fd865102ca02842319265222e005c62044a7976611ae2358b9c88df01d431486f30dde1a0c1d8868088d713d427b89f101da1cac235867301aa01d432884930fa511ae06a80ed173a11ac37c849301d2063407e9125220111ae27a84f709e62c943988b2681ab03b403a86290c3611ac25387310e561ce406a847909261be437984f502ae1bbc27b8b2915d22c9c25c92ab09ee13d42f18ae881ab03b425387390e561cc423580750c361be431486f109ea055c37784f708de2ca45748b2726e6130425c80d50bc70b2c8cb8ad0897313d427b82ff06220c14521906d15b9035636a80d51ff911be07684a70e6a1cc403a86190a5a14d437d86f908e616640b181730a2a41ec1e9846e894f13cc5d0846b80ea186407686fb0dee0f1c1fdc3fd167e41ea08ad249008202ac87b40ed822a2ecc07643bf85964d2a076c0ed18150e0e03a85590aba03c20bcc5810cfd04565d480ed822a2e740768165265503c635180f0822b03b40bc84f100ea045430b80a7014205cc0b683c719760ff41b58383077e1254332871108e61aec253893507b50efe03a86510a8a14ac2ae85590fa6118c13c821d077e1e646168c3f178e2ff45be85f5045a42144118c4a822b03b40b980750e0e179c2f183fb08ea11dc1b78619022a1a5449a81b8822b1c1c076817307f611dc03a861902da32ec328855d125503b64a2907101da2514551838508d6118c03a8aeb0e060fdc25f81150232058425c836b09c627fc0178b1181b203e2575c49501d927fe29885410ca1251660380ec926b15741bb80190a8524ae2ac81b88fbf156432841b997560e9c60840f1967630fa076c07501e206e438380ed0a43186488040ed8e0e477c2f1807501da14842ae837700322baa290c075125614845db41b981e201d4278907b080606e41c187df125614841b68b10925713d4279932d12691f7e1b6855d06ee006458840f181e241c20dcc6170c3218540ba847281e31f4c03a81b90c321c1c8ef85e30bce03c42a147d380ea1574290c55908df11bc61d83b1187d11be1d383a519510efe62183a7197906e63838bbd08dd03c62798bb3112d01d60dc89ff01e21f4c4ff80f109be01d40dc89ff01e2251437b87df09f214540b084bd0a42276a03ac1b913fe03c449586f9128a01d41bb84df002614540b18475077e0e2a495c0f113fe13e427b892b162a1cc45d98b02962b06e407887d313fd24ae07889ff03721f7c27c84f712562c543198b390a261824270816520e22c1259cc7df162a18cc07889ff09f213dc3958b38962b13e427b8af3128b03c45d989fe925703c44ff81b90df61f4a3f2c115005d1486290844b088e10d461e84a5186d148661d843f08a2324c2528ca488430f3427183da81e306e4078841188220e641d98b5c882331541ce8b6c81e303c41dfc1b90a4215c421040f189e613e41df84f715fe06e403a87df0716004c20880f10cca2c3427984f915ee0ddc2458c93087e30ea208c38b002606e403a841106ee25145b483a918750efe49589ff1752108c1b781b900ea0efc3f28377078e00645db83fc8fcb1f9461d839118a91f961cc83a518550efe4ff83c717520e0c49589ff08460dbc0dc852100ea13e427a8b1506ee006401880490a8616943f283b3195231bc5c68bd7077e32b23f2c4f909ea2d7c5ba8b4116922de41dfc3bf04861f9258ac94503722c52495c9ff078e24aa596c945162b30ec1d48b6c928b0ecc1d28b56925713dc2798bb513fe06e43ef8bb11256)) (q (ReplayFast.packedGroup 6 0xc448c94c25916a2d544844c1787623efa19ec33d068609ec4774931926e09e4484492d8ba2174c48b8b7511dd247660b892d123a122c9768930982f121c48e43258a7e14bc29e8537116a242446f8185064922e627588b8864b035c1924c11972641ba605c7270c961b925c9c4791725301e2e989189803199c34e4bfd920a09e449447198d521c6436a4b9386d60dbc5c94bdf8902247a0b8c1710e2117f62ab85fc8583199c1604bdba376209a5ecd31507220e9c8034bd79f2a0e447d04bc786820cf41684bc5832215442d5922f034d2f062ab8c00977b2e644424bb5806e154463481a2949b0da41b58c5a91931c5c52648c791920dec463479985160b0415f87010f312ec672681c926992bbe2ab81a28f9f1f3c4424ae18e021bdc34e40558ad60152567c36906de38bc7f38e390882411a4a4c8ff243624ca43ac359110911c6074847090d70dac1b68b5e84f7221413d8948904b02646c7481395e6229a36bc0810255138e0c580e715c20b0a238c36b06de124c238433186d60dbc49990ef0df211da18ec31921e10c1e47d921b125909ee13d8899063a0c1c275886a860f00a400d811f013221d48788319005214f4183431d84f62bbc44c427b84f6209444e43078436363a13dd21310d606045ba888909821c84205850d1012202c3fa883704f622843998ba910ea0c1c440831d05fe457a18ec36f06da09e444a9207114a0c743b343078e4213041b78307066222942718895111a214456888908663170436b427b8e421304909886b03022dd4444840b0a1a20442e884f906d60dbc5678881067e09ec43a8331103e196432b865b90fa486c448433186da0dbc35286ab0d5a229444a872d06624d1c25f427b959e220419f87210982484c435818116ea2224205850d101620dc3b088111012174427c825506be09ec437881310fa196c32c88a5103e138c3568894959f1c84260921310d606045ba88890816143440885d109f246dc43a8bb104f621bc4098acf10f92ec61b7836d04f22254354835911492eae38e848d0a0d252644292131755250e5d889430e4225225d8c71b0e3a25025d5c8850052006c9898af301312ea639986a6974322ac90d88b0973b2e7426a84d3123d2e7645784cf11692e4e0748470971b0a2c1514517831a145a5b8c36d06de1acc5b84b7989ca04425bac5eb06d60db4053840496db410c7f0843f20a12da61b78487091611f44a18ad112590e0e39486e70e061ba48e6860106d60dbc1c14b5f8bbe0ff2088c11123e92d7629485350b16129a5abc3290e192d2683991f29437286c1534b47830a483a545c18526452a065408a8b091629fa540c48d090e2a025a0c305137d2cfe20687a8895f1c442578b3889730a2c25c4b3b8c9a1a7a59cc61d08592cb65f883de864b0c948b24b29a17208e206ac4d101a92c9e7e7903508ae3892592ce2d088240b258ec4d3030243f258ac07d07a10926101824895c31be485a4a4b84fe2732519c4a509dd28ae326855e8f6728cc3d98a2b06222b823d9c30314950fd63d983f48eff312c3bf8194961f186421646a18e0e1bec350432f865e442a586cb0d0bf64ad2586cfd30bf23fb2583ce69046e3da2582ceb50cf23ae2504c97f141209fc4eb4a6b941229ac4cb4b038696027c03e817a844f419c78041ff9c26111c70741ad844e095c2d681ad001207fa3e0c361007e1f0257fc23b21812bf6332847295ef268c13989cc95eb43844d5827313a92bce194923c95d72e941504ae99cde19dc7394ae58bc20df2571c973059625ba56ec25300e6092a56cceb91cf60a7c6f1475d886e1d72100c2d7254208021c7d1a320e6451c853838e95a303a4332849508e52b3e1a08659103d2b360738cec95670bfc1198238954712940604a7b8316421a521c59126bd28e629a852d0b3128de30c89ff894a10b24fcc1b104d127c63339094928b0a2c8a9412b820e0c2c095492b930209fc4ec417582ce05d4080491588a244b242dc4a524a520fe27f91c8907b14d4296859e8fff0cc48e247f7812e42323f6c61f052d197639a860484930c7c124465b8f46134c355810723660c2c92886d721a62f6c32d865d0f091f9630780ad22b90ba617482968fa7155495f47cf81022d523cdcb4716991e660b582f88ecf1ccc8af470d8e6e457a379c6b91ce11bc618c83568ddf085403b885a8d7735cc6f846a38182486a340c0af26f917fe05792a926f9178e2c785950a85148638082f88a2b27fc15145138182494c15144f1807a4a6a270c5330a561662135c19b04d512e633382c2894f44ec300446f81020932236c55118d22dca235c72f0c0911a634a917088431a5424c43fb87f613ec28089dd1905104627f850102310fee38686fd0c090e0e34a906a861b15543e7919c856b02b422181b98c1e107a0aec4d3030247e20adc4c910a103ce3fb87ec81db0d2c2f4871081ab06048ba407589ee13d427c80d501da03cc9c180ed01e6124c03a41578536429a03ac0ed09be03cc06a807525da063c27b84f915c62bcc23c86f31606063491a81890a322c1451b86f906220efc26a8acd184a039c74b41198ae20e1a079c0ed00ea2cb40ab84df0232157428a851302c21cc494580f282af01d4596855d01da035427c84f509ee2bf40ab84e9031a182458e86f90a4219420abd37301d9) (ReplayFast.packedGroup 6 0x42c088802d123e24dc264815a805b042c44688a105b214fc297801b0ca20b5401680290a7a0da41b6836f0c66133c1989131060209ec14b821d1e563c3416b8fb102820f72085c88d0982139417288a105b20dac1b7815b0216194c8e7410b866209ec27284c1030e042c47685d90ba6244c4358938830f0cc444284f30c661c54355833f02120da41b6881f10362074408884f0a0e1b5436982ff061217d48b083df0e6e025c4ca410b866209ec1b5836d06de042c2558c41180e23aa085c10b066222140c384c10d5621ac1ab82ff23890d5e319871502121b5442b88110f5a141c8c083eb11110cc635581831681056e16c88a10c661aac29f852f003619441b4836b060e24dc27a810b02b612848c08331128221ac48b835707da3f0c22080d71c350d5e38a86ab067e206c427932112990cc631987151679056e18386330e2a1aac19f87f50f5a213c40f93210daa24b444282ff0e1a2502079cbab01e6056a180c36b06de486c172c10905b7126452642d9825a006c450836b06de249c45d82d9243624cc0c4894709062de449f42d9803604b445d83570662006c47f812d11760b644508925124e0cfc279871d0ba224fc08584c305b620243fa881b09461284180891b16ea0b92180c4150b5e130c16d880d1086219c1af836906d617642ea83ed11e609ec18082cb127a18d421f8df31f810cc600d812d11762de419845d1803604b45bc88ba8663006c09688bb06620d5e0c489468663006c49f84f511fe04b445d82d911422494493833f0e3a130c16d8809102a206c17287b504f60b2c3db42e58cb623ca16dc71d02122da428342d986da0dbc35286ad257624fa096c53f0a5e006c32882d51142042401680290a7a0db41b78107025a249c3af85d1128e1c740c0850b1012202c40a87610f6a0b9435286ad127e12fc0b5876504f6221410e8357052e0b6409480c5159e0cc422d849885b30da41b782db05b23b9c775843f1dd10d5e096801b0eca221445085d1128e0604084871d0ebe142c40488150f6a0b94352836d06de1ab449f84bf02c21f3c17f83568f9f04b400d88a1124e1d7c2e889470302042438e850b10161d841b5836f2436041c29f852f0ca204a40628499159d1d96450801b025a17444a3818102121c743af850b101220543da82e50d4a0db41b786ad127e12fc0b5816110161d841b583030f6e453416580c511fe03f490d849885cb1e8c38e84f3124a041c19f881b0cb623cc13d83030f6e0b2c17282cf11fe07e48ee88cc8cb717642e9891b10d6252a2e8c8a1003604b432d85d10e361c7c4a5924d1109196e1b6836f0d4a1ab4992893e8ba3228419f801b025a249c3af892506d60db41b785d112362dd44358bb311e6252c2558929127e174c32d89328ba3228400d812d124e1d7c49285d112964cdc26f893f0eca474c479476589f20cfc2ec881f0f5a1d922e8c4f911420cfc00d812d124e1d7c49285d1103e1eb499b84df127e1d964288471126504b6096875f89824cda096c88d0a7e14bc00d8651114204b418586330e2a1aac36a884f0f4611666ad8285054904b629f852f0036194435588a10e2a0c2c31993650daa215c3b288550fd204240628459025a453413d8885007e0dac3af8e3123f91d7e0e391551742342a00dcb710035196e999885080370ce400d43839b72309c6e1433986d20db427483da8037225419c88a107060c1c35684f50e520b5419f836906da0f6c1ef84c109da020400d871f184a1d7c8c5881a80370db41b483db09da0f7c014801b110a1ffc04c4383911a196c27688b9066e0e0a32dc4c31142120c38e886b0d5a13d4394833f02120dac1b7865b11f222b4458921b11561f3c13d88a90bb2206c40484070a0d1f3e38e9151101a2024421881b264e173c4fe465b898604244508bc310161d841b4836d06b21f3a19cc8a102120dac1b789430cb624844a089390906130c497921b11fa3044283880d108621d432c810905962adc3418301060618a44728339116d30461b5836d06de12ac608465b912a196c44c4bab8826469232dc9430cb51f3e3e783de8cb71ab427a833f11420dac1b6836f111a120c26188910cb61964621881b10122eac20584ab1111310e2e885d311122dd443c4c418ba21764478451b86d60dbc32b86590a3530de1f48c36987f1c5c187915121f247fa61ec36906de3f3422b902c987710fc1c88e2c986f0da41b58e1b087e3812616c36b06da0dbc70f8e2307d2385a615c3a91aa9309e21f8dcc8fff062c3ff4c11880e103448c4bc38e3a2f0a492c36b06de195c4924b6996d22f7e206894a92630db41b7881b24a21aa44984ba18a5e14dc92685988fab1f54435888897270c7c14582a096d3101c435891a8fab17643ea48f78cb223da59ec307067a04244968581103925368e38884860f0dac1b786570cb20c1a494c4f709ea24a24a4c30b229523d61b5836f11ea486c488465b86d60dbc32d493d8e3a04241b5836f0d062cf4492c659129124762c088fc91f30dac1b786570cb22e8245cc1091499146e494921b11f104265c988b908f2042428d87cd123e11f448e451b8a36247245cc91d08f6140c5ef410997262474240810916d2247a28dc485265104269768b93123a463c04084c108f2304445c84df0a3613a449e8885129a2494084817f214a))) (q (q (ReplayFast.packedGroup 6 0x202447881c5043a1d1c764825b1dd90b5e00d88b90d2a0cc40fd836906d61da421f82d68663006c184859712410c26184832583f60da41b58d1b05cb0b9468e4309861221ba187c5d907e50c260c380230a6e070c0e981fb06d20dac76583971d910c1e12382ee860307ec1b4836b1e7e0ea47a742e58722348213dcb611a55061e084818704f62934180801b13e20b948aa849701ce061c88f85e116ea006c39781fb06d20dbc25c83070d761a54300430783f604241834301803627c4172915516ea125c8a980e7030e0dac1b7921b03f604241b4886309720a743b48301060f247c48788af12060c0c558430185ae10fc0fd836906d63cfc68d8e6503ba231a172c1fb06d60da400d859715bd0b6e24b923684f7039c00d81fb0212293424b894112421a1c13d86f5116d0b5e0fd836906d60dbc7a88f43072e348a13dc0e7003612e4343919082b3183c022815883f7006c5de81fb10de09ec13f889c84f7006c397874105ad07ee0fd827b003507ee16b835105b62dd44ee801b02120dbc4448899113a2b4492d8a63112207ec43e42db85ae4dd400d42d790f20424526906506a60d4400d836f15a2125c44887d5113109ee24b88b883f747548cc4187977a006a0bcc72f0b2e1a6a0adc7271581056621f925c825b1c5c285401b8036042416d812d18da0da41b58bd4825b0dac1b780e908ee037e38386f90c09006e19c812d06de0db400d890d04f224fc44680df1266104c0ac818706d60dec7fd40df825a037c2388946825b1d7c0bc853f0a5e19440c3888d114218cc0fd8c8f025a056413d83ed0e2a13e423882d70d521b540ad884f1036195c47b42d782b2006c1bd836d06de2ff20adc1fb0a7e14bc3288187111a22843198c8f025a056413d83ed0e2a13e436a884f103611c40ad427b86d640120fdc88d114218cc38a80df02b213e400d810906da0dbc484833d060e09e449b86a90daa2154427884312622aac2ec88ef04f60b2c16788fb11960a2c0d8913882f322e40bc80df05fe006c29f852f0a7a14dc0fd888506220c3c45a88df012e0c920fdc36f06d6062c1ad86f920d505e617f817921e222120bcc47106222234450863302b2061c29f852f0ca20da41b5836f1fae4014816844118760dec06b88b081bf037c172415b803622843298657120a054e145919681bf228438e850302b213e44468187003604241b4836b06da0dbc31986350c5a24344928279127e130c0ad880d10221fbc0a983bd01be23fc1a08179087e127c7db83ed103d05e61b7836d0036243413c8159111a061c29f852f0ca2409c61e84ef01ae30b206fc36f06da243413c893f02120d7c1b5921b051624cc2098ffb08be3c7c1bf80df2151056644688a105ae07ec44c88a511421c740ac888d030e04241b6836f099e056c4068843060221ac18482790a3605e449c430980362202180c1091142061c44684cf02b6202c41b880d10861c740ac81fb0d521b5417f88b9111a21ac450810906d60db41b7906b0932194c37c8707243619fc5558405123a0b2c0b2835b110905660fd888d030e006c450810906da0dbc48d8901122e1c5413c84f3099e056c489880d1012202c40886a90fde210c3fa883726c61b5417f830111ea195c209845f02b24452180c71502120d0432c867f103e2aac2f882cb12321c3444242e5830e14fc297865106d20dac36241fb86d20dac0fd886b18da2f520fdc88d030e14fc2978651003622841b6836f123624043198279205a244c20984711221061e446853f0a5e19440c382e507220dac0fd42e5830e0dac1b7843f072230aa0fdc3a91abd061e0fd933709ca4cdc0fd81870a7e14bc32888a106d20dac1b782e50c6624fc275894706023ee41f4891b10d62f7a180c63306d60db41b78443082624cc25580d7186e246a172c53f0a5e19441b4836b05b33f0c1ce8d5083f7061c29f852f0ca222841b4836b06da0dbc0fd82d905ca0c0431988bb1512132c7ed8fbd08260fa449984ab12350c061b4836f1fd63f7c24e88b309aa2a22172c53f0a5e194400d88a106d22434483863309923faa16cc53f0a5e194400d88a106d20dac1b6836f04f22d4448689010c6644420fdc53f0a5e1944450836906de07ec7ef82d78c6622920fdc01b06da0dbc0fd84ef04f222020fdc4df08e222442098894830f14fc2978651003622841b4836d06de07ec7e38fcb0c6610ec221890d030e381c13c893f082624cc06b847109dd07ee1b5836d06de07ec21f83911fe907ee29f852f0ca20dac1b683911ff1061e1b4836d06de3f2480f843f2041056e38e850682a70da41b6836f1f8a10fc809412d86da4072088c6b5064e44ba085c65905961a0a016d01d0d9a3e7200dc01b031200b200dc02d0216006c1b488a1025a22bc442853f0a5e19441b78111031a421c45582cb0d75044616c810b110a0c14450812d115e18cc29f852f00361944088836906d63e6c7c883971a810446085888505b2228409688af0c6613ec29f852f003619441b4836b05321da416588ab0692465c37c87010e0e237432e9350821704b416c88a1115e18cc29f852f003619441b4836b17422372016c02d025a228416c88b5115e0cc44428633173a1c54355810b15e6229c18489bf0daa054c75b410b825a228416c88b5115e0cc413d88a9110a07ec409402d85b2) (ReplayFast.packedGroup 6 0x1c140bb86fd02d21b9c14f850701f910863ff864b0fe100463ff84fb09fe204c21e8431103a0044210855d24ae2eba008c7ff103a1574409843d002120764098439087a1c143f886fd09821b9c3ff829f173d204e38287f10dfa130437387ff259a204c61c8453053e2eb240ac3af15f1204e97187ff8dfa1c1426086e30fe315b43ff87f116451ffe27d84fd03f61ffc26184c914911ffe27e84fb03f6291c2678a448fe315b427d84fd0fe228ec51e47f189f613f426984cd16311d1e2a9916320e915b606b91268a0f1a5489f445f93ce133c500442f8c1e184461c842f18190d46244913286730cb434e425186722f7416186f704a10cb632686450a6d09f6394865b0c0904b62b6855b15760e2a06ec247027e422204ec0ad08821072013c15f004e228c196833501b9009e22f815f004e0ccc19580dc804f21a41a8809d02be009c438850706520c7c474817f04fa21fc04085df24962d5432e889f0ec2225c246880b02590d4604e84d3112e13345d98892855b195c2428e6284df199434e40dd84de21c204ec88701ba226c04e845f06d2101c44b40dd813a1024443409d813a17bc06e8871102609f206ec2710135027604e815f10fe0374438831904dd037618f815e813b1ffc1a887f102be026c443889709f2027440980dd066a228a06ec88310d2041c0c0815f05fe026c1a1819d03323304156880910f603743a34813869a141a3ffc89b10e24934137435186a209bc0af833310e11fc644d836908bf21b404d845f04e6141a1b4c3690cb91fbe29f80fa80bb017460247e982361afc18f933a8fab01fc2dd82188fa7061489481488f9f029401747b78646082c95c85368f5b468c3d2c40124011e6e6bb8fe5075240ca3b2cedb1a120ea476a45398a7215cc2b88061005d17662c883010d6e047212ec5d904b9055638f82b3059619640aa475f8dfa1bec0d48b4d02f6418c073853f18ee07123aac5730332156434890970c2e16e429b45758aea4d4a00dc01b16b91c9600d91f68e33006c52145e38036178a37ac01b12691ade00d86b68dab006c58544a78036129a078c01b01e11b4e00d92ee8d77006c9af46ad8036467a321c01b0c851aa600d93708d4b006c7b54683803641a232fc01b145d196e00d87f08c93006c72a43bb80360eea31ac01b176d18b600d91a88c13006c8d345f18036488a068c01b01a1175600d90b08ba7006c88345d1803641722e7c01b2275170e00d90908b5f006c8724543803642da075c01b01d514fe00d90768a7b006c83c402f803600ba29bc01b0a8514be2c092448a3717e496445198d96172228ac261049a2bc2285c8610d961d543ac882d105618fc292885c8a1308d411b8dba8a0f057c194888285832f8c6804171833a0664160416f82de05c216ec18105b913ae0c088c886a70c441a94277888e09da25cc5591ead0c3e240830e8957011457744a38e4a2162250cb4f0f35127e2f089f885d302f417444838d664c7223bc03d0fa511c62a9891488bf32dc04d430780e60c1a03ac075174d105603a8c32882701d45b2440b80ea321a1f9c07519010fb603a8bf287d701d460743dd80ea306a1dec07518050dfe03a8bd286f701d45c5436f80ea32321b6c07518d50d6e03a8c7a868301d4648431380ea313a171c07518f90b7e00d82550136455a16ec71722d10b1e38b831285671c7c99342b18a9e170a13ed309013509be04d826f1105057e467815e84d701d4610415f82be066c12588bf013509460b1835a82bf1d9c0af40dd81ba0afa0afc19d06b21452079c0e926ad009e10f802703360064412409b90ee026c135836d1135026e0798877033a06640cd924f21c6098c38385cf0df61c0c44d809b02da059416382fd216a1c84441815f04fa21c20afc883030621fc43d84f304a2057c19a88a3055a0ccc43442ad8d56060c1a084f3020e330426988090c921e8c3a382ad05c5057e1a0819d0332066c78a8ef302be3b42128c2ff04a20dba079c0f3112d057e16e82df05620acc0af436d8332066c871426b81e621dc135836d112d0dbe441887f060621a21b6c40b110d09ae05385eb04d503ce43b924f0df6066c0cc826302ca146443b924f033247cc0cd826302ca1c1c163819d02da1c0c17e81730df6150401580210c1211e48c384df085a0db4451887b10fe224c445888f0cbe03ca1b6c7072689088611087a486d7263c740436991b22b921afc33505450d5e0ce819922710d4e266871884a3066c04b825086a3067406b832b05410cf60ce819b0646450219cc7010df20c649a382f886631c74913432586660a9a184c46323b50bd617c82f50b72151a16bc68d0d261c4213ccc5b05ae09e41d283931aa50c0600d86b90d7a4dc216bc2791a860e646a2427987420ecc1d68fb684ef112c21a8fda84b7111c22284311fbd07ee26584d509a22cca0c3cdb51f46048c7004109830205fc4e940e195ea09da011c9eb149625da00dc1090036293424b802301c20c92011c023081a2262070c1fb06d20c041cb8f40804707ec1b5836900462b7a014c72f22cd008e00d83090b2e24841b4801b061207ec1b782d71e860dac79f88b90d2a3d3460981870b2e23f41a08109004600a429e853706da1aec21d8ad1092e035c49792d51282346c45b80e106f609e41ce81811232242c2848b75020e)) (q (ReplayFast.packedGroup 6 0x110c7b748c78cde19ac29b48bf93ba2caa45dc21b0a760a5a2dbc5b709fd142628492f09173451c90088d0916f115c22a8fe88d83188c36042fb85f622dc69883911a5d22de1ce83a91f0922d6435908e91671b4c37348b19e960ea47b448af84d222b60b281730daa03e2455c5e50ba6238410d48a9874a34e2453cd191e5e0e5c79848a5999236ac1cb8dac91473ccc68c83a91e5d22866868eef07523bb211dc23b11423ed433d8faa914319e433e8fac913b06140a445d58baa34f444e8d348bab17547cb839d1f4917562ea889d87360ed4698489581ea03dc0bd467781ae1f4a2eac3a31f250b1e97d8dae84773cf479c86771e6908ce4b289c71406282c16389aa8447302c380815a8443057c39486830c01044e11082230466044c8f989dd21e207b44294221844246f2119c603112a088408985d5047633cc73c83a9073a39d41198e768bab180c6818eab07520e747478e9d04670f541194223822622541108223113a08ec6798e7907520e7473a85d51ced22766818eab07523a3c8b78b868447088444e823b044639fa44ecd031d560ed4760489b93a6101c4e547a58e021bdc34d454780e6151c8f2423388024da2110c7a5046e08cc11a8db711363e3c2ad8fa7044234fa44dcd3f07523e9a3d2c233046e3ecc7d383b51a7d17561ea87a48a8f01cc2d7813900b617521b5c185104108e61a582610ae608e217dcf931a6a0e5c7c342398b321aec2b542239cf20ed4679422187522e1c7c74113843e0884111889b03da0bec11c8cf31cf20ea41ce8e75022639da17dc237046a36dc69f821f1f4e0ea41ce8f8f1f32044e024805f0a8e01cc299811304290886111822106d50a568bf82fa84430884111c233044608ec14a8e5c85eb0cb49854295913a226a089c15f005e0714089829505e9227610f8ab300e608542a38533047608cc5f0815f03da2274087c89f013214fc087911f10aa034244fc013008e421c0e2489d843e2acc03982150a8e14cc0b082f5030a4224009828b0389226e10f826d0e1a4ada44cc0b5005d225e2fb9038912b2acc5944893947e4922448c989130a0b2c4cb40cd819a1dda447d2171b39223604783e100fe0932445c1db2491222612382a6819b00ec6be87570199221e947819e910b1b443679040910726a413989d291034c644c9487f8aaa456a43bc551218a435c0d1451d846a14723a7c23510ed147643b851d0e9d21f686b851890f715442aa8e4290f31b2c1864877807a49bc438474f80d61d3c43848758bf21462438c03d21bd206612185ab08d906ae32c81aa8bb3176c3024021803e008400e858b0bb112ce259816e8f97486450344bd8d6e12f2293c54d0d962f6c28c4347a11e09b2180c347060213fa0dcc54d0b560d9424e860f1032149c3e5879503710fa61f4935c822f045c089802e90df1bfc302486d8bbe235a15cd2c7262906ae0d582cd057121ae0b291a086930d24073817a90d3063407381008dab034c06c82de8d131b54344425185160c641284867a2560f7a42ec1dd03be36021f8c4d507e121660c680e91361215602d805702f50276307809c826304c40bd48318cca125434e4825904a20c471a84511c1520c621c843b1c2520965618e3c903f01ec0bd415d8d560c2c0ae481584c236ca3f8d32f0ca101762a881a0801f003c02e4755801e1d522bac00f0ae90b5e00782d68fdb003c58144af801e12ba3a3c00f16711c460078b468b9b003c2e646ef801e1bba384c00f0fd903b600780ec80e3003c038461d801e187230bc00f0c2d1bf600790608d93003c9bb4699801e328a30fc00f0c3d18e6007920e8bab003c2ea40bf801e02fa2d7c00f217d054600781508adb003c890456b801e16ba283c00f212d14060078f128163003c05844ff801e1c420bdc00f02f50fc638a83f089fb09cc4e744fb8d761a72217c00f00ba0e2a20bc5f90e091046006800501050fee173828b106105de93e8caa82d314d4296859c802315ac40b400f802213ec27f800f10aa1264971869516b2105c57c400f82ee05a408086fd09f61c240078501224641ac34d9281224d003e0088b7f001e13ec27f8b59224e4b3c5b586990932183c3398746802315b42838859001e078401b801107f61bf427d84ff0e1213f424c86730d36449c20892cf250220942aa81a50eea20b421786390c7a1b0c27781450d92307c3668c448d930e5c364442f885e183c1cb8c528adb21742b6450790ba15b4893926d0a0e2be440a88671869003e0bb8169103e2d2c5ca800f15f2104494087f11799003e5a5857f00220fec062800f17020f641d78bc890cf0ed45ac485590aa15b696884110ada315a2cdc52d0b3521761db83a107662be42088c5090b305dc0b4881f16a62e6c42c8411250230641cb8c1490b300441fd8af9001e2e141ec83af182921560bb816908f2040234ccb7f16d610fc5ac450189fe140434c852915792146012821a904b2dfc624839718cd207e06280f8903b08b4948481385561a02382c23703ba2ed22b6c7050ad91ffe2b9859c8e0b0e8438247f1872e2f222b6c56d16dd1c161cc8b668adb0e7463f41b9a6f200340dc44318156499a210c96912c213144b140118ffe00443f884fb09fe192c24c40118842004421892d28ac74abc2fe4011802215b427d84fd0ac510c63ff87f10982) (ReplayFast.packedGroup 6 0x194215cc2b90b822f647dd839b1fc5170693f8399182d16f624a8aec8a1300dc91044e788a623a2262ca1d14220b2c50a44ada0a612b41da83a91e9112b668d83a71a51127e29485350ca10f461e884ad07c90fee1da8cf6877f0e6c1ce8d0086d742041b5900f076a35721b5c39b073a35fa1a4c0350fc90cae69883991a710c8e6a7839d1f810c0655d911285fb14fc01780b101f909c62dc84fe847b332467882431a5508de1218f4a842f1cbc00d923f0c021a6c2ed832c842b29b453c82cb152105869b68216825f037c1614113918e465a06ecfd72306382204fcd470752351c1ce8fc31c0a110c7dc4051847a014404f812f10a5027e9268051004e08f4089821f04da0d2c2f080dd0b161cbc2c881611b1e085434785cd013e0c041778acd04be061440f4215843e044c11e805104da03740b08d8f0b221cbc2f0834b027e423c3aa869d1062199c638936715760efa0b0c5e1069631dc49d821502c221ac485914e842b178463b893b01fd037610f8113047a014413680dd042a44f42ad8236842b014410f826d211e044c11e80dd0daa044c10f823d00a24dbc9b58d8f05ce20f415283230fbd04fe0b2910881bb178463b893b01fe21ac8a7908f0ae64dbc2348efa80a3037410a805104e204fc24a8497117e0bb60538c71240904fe138823d00a2165409f427180a208f410a834b01ba044c10f82711212125c4ee92e5121607b2138c21f022608540f681b301fe24ec0398c7704e2451c604890284e308f40288595170d027e1a5826904ca173404f82ee82c30d2c483826480a301440f6908b047a15cc06e85990ab60582028c21f00a2085406e823d022631dc49d81ed115a15cc0d881b304ce236400b88bb1225085606e821f14ba0d7410a4235a252421c487423383160d1485690fb121d085606e821f14ba085423c90ef0e5a09c410f8a5d02260cac18c88b90b8208ca10ac21f01ba29741a2823d031642b487d8910821f05cc0b286d501f9037608791d3249a085406e810f05da21ac24f823485db043c1a5802701ee363c0f681b304be225403d890c846b037411e810f043e165c028886b04d206cc8a79129042a164c2c682371316087c02886050e521be4134834b004e08f4089849906ee130c1b58015002e0cec45d8211054a14dc30c906b26d210048bc83d3046a07ec210423782c2422a10ac0dd047a164c09fc0ff1b36422c1d692570a11037611e810f043e044c2cb805118ee24ec07f85930b1a009c0f6886b225206c48a7813f0092181406e875e827f044c10f805118ee24ec09f821f08f2044c0288c771276009c11e86050df21ca419d821105ce14dc152861920d64da4200917907ae085458388b1046e33c41d48e64842b08542619119046e13140fd9038842b130c88c8237098a07ec7f483a91af5043e11e821f0b2e014432e810f047a165c92684e71b36422c2c9858d03da126410f8d8f022605841bb8013002a071447b821482c314241d48b2a826f16f429b410fa49a08f42cb821f00a21634089917f0c0a1bfc39482ed02c2043c0a0813710d60d22087c6ff004e0cec0f6889f021e47bc037875e82c305840b28185067607b417e92a307f50bb611e85970b1a087c02886050e521bfc37c811324d20bb448e832111e50d261a4891091e723cc488491d830a03744798013268504fe09f88c28603162c180856b0675246e30f82a492331c7438a8b34922f154c2ab8b7b1d8924564668e3c922716642ac82a4877f0efc845491183da243e2b986fc921b03641dd490b860e01cc82285cc92130d2c8a385eb120f0c1c2e6490585160cea481d0e7046e4022480c7070df61a7247fce19072e33a247ec6b90d7a178a458c8b11a5520fe7458ad9087e3aba280c501107d1e6e3cd88fd1a9e0e946b648fd875a0ecc7ea48fb8d720bf247cc3a51a4123c67a28f63075234921dfc509072e0efc28483971b2a08dc6df488f9e9634ac1cb8f5889cf2d1424684e6846b223c11b82351ba1235626988d48d7f1afc53b423d8c0608f2477d0a723b5152e30e911684e3282c13889ae847b08f42a548b98466044c17f827112a626bc4ce82dd1351152e0fb92b6877f08d496f42f58cb20efa063c54b018d08f617a823d1172438a17ac23d043e23bc45c826505ea014245cc23d117115de1a5826504ce015c47644e380ae070a17ac255013648a40b2826304ce15dc2f282f4847b23c4089823d09c623d614c8a7a847b23c447a821f173201448d7818b03ee0d2c089821f1b3e422c11e83b720e6366c8f991c1117e003c249838891eb23c410f81f7022601cc49d8319218e21ac5d188f51d0523de17390a691eb14cc67648f386760b9c8cb423d9b3e08f484548f18c0623ba11ec23d0746374c11b8d9691df087c0fb8da0847b08d411e8d9f151e422a35dc5e104aa026c1a5872f0d7613fa476c56d038523ae4758e8d08aa3a42475c45308ae3afa474c8b720b12396229882491c3209422b9130907f1ae429b466d907e19b429b44c592c2258c4b48959098a30fa45dc3fb1175237e4ae89cd13d24b144f744c3939a27b416589b688bf117c26184c513dd237635b934e817f02fc88b48d984aa026c63b80dd07750bb617681370675234651983de919f115c22a8fe0919b113422784491fd5232e6908f6707463d3a464cdf51efe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa52158c2b1108916a64b9894f06222602262d27904e22e8a23fc03f186111f62d68c30856342f415842af80720114678401b8c062cbc00d42958aa231a40d341758c2e1f7a00dc0ff2502006a0b3c9e511da27cc23f8a04803703fc06980d9003608440b38111234609e20b3d07304f104462f0893a803703fc94080ff004e044400d859102ce43ec926813f211e0ce406b853b01a6445c0e4847d0b4a03140ba85ef0422087c14a8ae1124e082c48989331cb6321441f420b8416255214ac29f0902092a10ac8fb048e0be2088c0ff250203fc06b80d3018a493487d80270bde084410f8a4d1762044438385df0bba196c84a88f1052a08542628a690a5a134c13c879b12ea299456b8d67205e27fc5da85ab2029044652580ff027e423c108883d0b520abc19a8111148116a69b791390532092c3cc82528a7314fc29c42af94a229345d880ff01ae49342f78211043e037c30282e3212a1c4c2628a69042a24dc3cd87651012299402e8c850eea169c2d487a1178e206c157896e852b493406f9095098a29a410a810909a624dc40587611292247c013831f0de60a54105853694a323c4526c1c91501292e07f80d301b204fc01382110ab20a7c56e853f0a72167a520c2a325060a9a51fcf531a4a0e5c7a24a279e8a0ea47b14929944e24a468d4a1f97ae3e223ccc2470f322fea0f3c1db03ce33ea4fbc0950099241e2f0872490fb154443e81a291ef0f1c27748ed891211ec4fb45278876149a460c01f14810846460821106ba3682429c853244923061088735117b07d430242c5a4020b123f2d1db0f311c6606b80fe8ccb012c352448783161a92240c19b147d11f62408a8508fa29fa240c481090e29f20b3c0270e5e03fc07490c30cca2bf441881670c32241c9294211842201444b545af8336011c03992790a7e16ba250cae312fd08465f787e51732368407f81c90ae62b3408081650fca1cbc108914f037e454c333829d0d3908460fa87e511da03fc0e48573159a04040c28165117a164439784a103322e6446087550026017c570869d0d921c6488785a504220cec361837721ce076c447917d114923b607f81c909421f940fa872f033223043aa801f15c21a743648719221e084438482a291831cbc9b388ed22a60a7457047e591b201443f248bda546151c8a791888baf22f452d88c1141e298452885d7126d236646c8a1f03ce23620e8c403014a46220e4c8f7039207422bcc6990a6d0b16657838718c615e41624a498cca0e32523cd15148e35d41d38d48948f0ed41d48fe2948b33f41d18e989487495c1ef4a41803a047442a4a3f8c820cb251ec55b0ffd28ee00a8376945f288488746418b6a16e4283463b81720a5a28fc6410a3e18ea516c8552311289e1d683931a39287e0ed8cfc943b349c3658d2a942f156c97548cd919a07fa182ca17060a2b4c5734a17860a0c441818ada928f47c48a248e5928e069a0a4c16b0291238635b84ba817b00bc05cc0b9017920961ed840316290d1e1a38da08b6f2384412845511c90c6e3ea831b17e116ce2d985b68a1711542854429894a10a2476c6c911d9270e1ff83fd240a05940b989c293770c7c4dd4947808a251a50acfa31b8e04847134a1396924812508c2f1253e0a5a3c1c2070f0527f62dc82d6937f47b490049b7866a088a4d8c6670be11e5e299852b0f2d263e8538aa32435262e368812726b12536299852b0b39252e1968900920b0a9c48282a4928f00f40208d8890cf219c126459b8a6a166a4a1c439208d250613f89d2860b289c5208305145924fe31a8402927b174c134493ba40618b23c1c1bd0a6d06560ca87830b6105260b181488a8f2e0c2a3434988860d2228dc0510a35033e0ee80ce919f113c467481d8aa22072085c71f021514be38d852e8e4b493c392493980a249d2304c0270c11170e01385c285070144141428180a20a0248cc71b123124de0c090ec86a31c741a8456d835215b2067c037019d1dfe2a7877e844b08945fc446d848611b248ac30b23d117c699c85f08d07057c34141f580a207d2466c445122907fe49b88cd03fd24de7f08fe708aa383209bc027026d24d612383de922b112c48a493395ee25da433c90f04a51e5e29d886687a30f441ef42e9854a0ba41534681a54a1e5c34040eb85864ce4075489d82be034444e4931849a0b9c10e492f85e2092a472c43d11ca3f7a496cd2103ba39a2173c24d05ce094a356d3390d5924a61d08f3e924f0cd4605420d841a093205ec0bd02f5249686f91cb21890ce62c5872f0e320ce2490c31f17e12476397869a92272474489491f94de299c1658a70923b2b54188830314e5244e50f8a131429243e18f8b2c921736cc00e878888e714f423941378b9e04da470d13111c24524412490983ba3aea483c6b70b9e13fa336c66d09fd006e397801a92070a048c2819e85bb0c2c16e48f7839233c40e98e4491e71ca437341c9839207740ed8d0691d301440fa846a914f229c366876891b334940ee8e6a8fcb1f94243848b157d22fe1cd8d5e917734e47d583b51f4122e606c80d3005d0cae45c832b07660e747ca48b99a6a3e841d08f92913f0e747424853953a2abc1648aa082ef00f40bb456d969a15b23f2cab9091a2ad23afc36517891bfe1d18cfa8c0348ac50b44cf89a2133c50f45c18c2e) (ReplayFast.packedGroup 6 0x3dc4f3475b87523c6a064c75b01911e0603487810ea642ec882808706164a42558c72d0e523682557c6ab06162c722bcc5590d2a15e43ef4aab80d643fc8e591be954f097c125476982be1c9c2c785950ed115e636e86d90c2e15e205fc0bf02f51b8e3d286e295430b1490d4a9f807a4a5c3884a9d8aaa4a340d241cfa4e6472c94841cb8396073a33ecae90cfa19ec76146d383ee08422e0c55909fe1b4c2e04a91a3e64da2547c1f5249629720dcc569037108de73282371b55270e2aa89c28c7b1dd4416863d24aa183c78f4a8d9cda2f047a34a8988a22f023f8c5590fe122c69308908886722c4219466581fe06343324711807a068a29fc25f0a8d0b7e0cd853f0436086416f871090a32e5c42881c4818705b40614467873e119c6804a85872e3ffa540c3d90dd129ce6e48ea914e640f21cdca81076a0e6c6ac4a81a0160e746bc48bf95020ed445f4a81a0220e746c04a499ade40fc1d19004948f291c5244a7f9d5a41041218dcc94fb0e8c6de472b962e408a233c3a11d3502fe23380be835f15a40d746e58d6a1cac37245758aea0e3253cc2ab1dbd29de1c4838700264cd2539c4f120311a8e35190a6922324440fb4a7189520f6a417c82f1fd929be98282a6922f245c86e4a6d8332017c0174a61848a33ca522c1a9169a421c89486fc946b32bc4f8849894230e146534a0f872e38524fcce5904ae392a148c291054124268ed81f2920f241c484450b8a9a142a1cfca45076e0e7c67b471782f602e438b41cb9c9e3aec0e58ee4818705cc06187ce91ab235451a496183ea27e452e4943836247ca475c8eb1bb509968a784e304c90bd65298a4f141e298417a8a5e925b256c40786331b05079e0f3892c9163250c4588a8c921324246bc41c18bc207022b6c56d038913262648960927b127c94584be91a7043c8a748cd95d60a9a3dbcfff1ad20e8c81b41d583361eda0d6c1d5035922ae44f8ddc8d7311e446642158d72085238bc07b14211af6013893c8a07140c38b420b8d7a082a44cc037006636620cec19d1131118638a84608473066411c4235a4f608d23dbc8ab11a506e621d81b8867b0cf43db4a1580a22662443c03d110d04960928a1494cf006c27f4a218a6a19ac5104967887e4672356d20303761c1c35642f78df20bda4afc95f14ce259a534c6331411299e33d867d207d231e6968d1b087e348a32fc0e7118e197a531c2cf059a26ca45dcb9703e50ec61d888ba94a3160481b43b187620ecc69e45e7a0f60ffc2f3838c948f291c22a843b1c45029620091a30149276e4f5840913b5061e0c38a4d807601046cc41879bbe00f46c54125824a061a525c92b1415292652390270886389a523ce2d205a10f481d490d836618b222fc45f121928fe31681c4943324640704a079f16158c73e49fb8f9e100a4f4cf87178239e24e1d28d0341255e01b806290cf170c5cb47d38fa6219c1d383a91b01170e8a385c2814731c405180a70711170e2e192010a52317229ecbf11385049609281271b15036e06d853d0c010186030802e90bb217476181eb1a09250e267843292330b7c131490d921a27a2287c1810a1d243650384c913f5241e0f581df19fd23b62e191a287fb00e40218cd8817b06a45a6819b04be06cc10280bc814b0ffc1fe80a5038123a6231842a8f671ecc4ab892a8b87451c90085c3263e098a459c2df04cd1c2e523870b11660eac1db8d4491671c2c7e983ad1ad5219e6a883b51fdd1c86206897c8e2f246438b8721166d1f3e05087ce90a3015c20147d3a41640fa385c3b3074a0ec46a64601827a04d40bd42f39fa640a421f903e84ef0bcc385860084b7096c13b46019d123a42179cebf1d623a3212dc25b0c021144179460184b6250c7f344338c0229fa13bcb6d04ee3fac219904a8f33409c81d843f1fa11c2e22884391d6519b601f8d9885ef1c04383870b0cd90bce21d8fd882330a2c0a9870105ed022e04587d2803716e417988510e11003e00788ed001e22cc00d872f0e82219a00dc1c9001e165c00d8695092e1254459821f0b221cbc013860521261d042ed85cf0f322fec08c48b391d2003a25fc6b7097d052e046814a9163135450c48a39a1625d2007c00f0c051c7638e867e84fb09f484648a1831a421a3b4c5430dc91a0e39486830c090bc639488b280c314fc030427d81ae022a007ca3f1492034c06c890710ce292406980d9120e07b451f801b01ee037c84a802704fa072492685ef011e24349b7883d0fbe128410f88a1116232cc1238bcb17f6017415188a305e21dcc00790bb15fe1da2524ca3f10d6423c43381ed147e037c84a81c9249a20f4250802704fa087c2f788a1048e1f7c1534a3f83da493451f80d301b2241c1364a3f83da49344358346940b2a7c55c82cb154d04662f7811912ea377477f91d70f39022e048808b0a7e447a40fc077103d22864508cb323ae22c24ffc5c921ae01723b6c76d0ee5227e4ff889f19e927fe1c883a919ed27ce2d5917c91ef0f9447b83de811b024c046853e93cf03d44f2c07123c90d2633c8549069125764ae89e7099a27ba158c4510d960ac2459c0271165255636990da895f11942574949925228fa48fc39119c123ee9538cf091db009c10b46638cc6292241fccef1f061b3c7be4799852607d418f82a28ecb0e446af465b8b5a)) (q (ReplayFast.packedGroup 6 0x20c44d9830f139d024e1a282610ea902360468247012603f40ab819b042a48f493681d517de03b210ac19b02ae0234123923d03aa07ee30180e083ab20f43ef419b81fa066c03981571172318414e808d03ee07b43ef81b300be2fec10a90fb0fbe186430a87f1037f0da4835415782ae07dc1a2819b0c8219142f14157868a03f402380730336055c34a864101a60cb435281650a71055e0ab808c81fb03f407f808d0d2a07dc0abc09317de2afc123923d033603b410b80e081fb024c0468247093e3184466855d0ab2091c91e81f717de03b45fd8b93037e2b6a076c2470406244c8274093812e0236039930300e6023463082191746024c54392a310f603b4328928b119a0c640ab81f701f9055e376815713ce003c2cd4157868a03fc30a886b04aa071c7298617147217bc39a906b26d245ac96d815100a2055c481911882af28145464151884243ac0fd8b1f09a62c62076c093011a31845d1849f0ab207dc0768319254603f607f886b093e0d1c0e1815711421262076c1f710d64a8c150828b03860d1c0c5831d1185024e0468c61174601cc04982df06420a42046c34500e6066c32680ed030a023431c80d703aa03f44fe821a81db05448f380ff0d261a341a280ed0b6a09c2076c3450c9a1914039819b04320cb42e980ed14ce0c1c150412b89a6060466090cb02550cee229883282f30d1440f821c82df1c844bd41519732054407f833b123a054415386950e5e009c376864d094d05461a28667123a1cbc8a9828d0dda0b6c4f88027053a036406b869b0d3a05e42bd85d10b221aa4940866b112a173c0a885b302de1adc54b433b867624766d0925b14b90cee1a281f522a60a6c333815313e2009c397891d0b2215ec2b58863067528c635a89268bcb17944a54701868a28c2280c7010a012b9e00a80250f092b8e405876110121e8c571812a921b191c32785368f0b243439246558caa1e12571d2852365287e225844d01050e4e50f8ae307420e4c6974ae39f0a0eb469841d18bbe48140e84ad79c0637647008ad71bfe16ac20b8cdc95af2b5c6fe83d51b0e33746ec8e0324661ddc3ab8e031bb2090c8688009007a1d3403181dd1bb12b5e56b8cdc835b420c3bd81ac95b7003c0704ad9845a312a56bc3a91c0120ce22880828dcb20cc4ca4327864e1b9233ec67d160a39aa56ac1b312310f163ba882d07892b3e92b852d24c929a62318498945f18649324a0f8ae628ba500c46318510ffe3e783fe92d3180c4be491f9a760f4c69947f988ae1fe2286cfaf20ae1b3482a45038a061432467c1ff119e1ae422990508ff3154c05586110ff1246e48d83a9141d246e48f8ce28403420c3c98611040100461b18010899725744b484cb140100d648d8ddf006a33ea530ccc714c2340a087c10f04d1279e29a86ed03851f0e05289dc8dcf153449245438a861b9a291c02314d2292a002c005034d0e063b787750f8620b41c0852310bd242e933800b0a1122fe23284988ebb1ddc020875c8def192c567417182e222fa335c34513cd197e2a790c486af0d5c32f46698cd646d22a0c5410cd1006e37b801a82731cd4849413184c2242a04cc047013204e41a28130904b05b441244af895e152a4f2c34513c919a629a866880371c0c00d498b848a262a3c1c19b0f0513a627486e895a714dc1e68136959f0cd411148bf8cce192236bc4d307f733043d4880b03f21d8436b824c877f22fc52442c185821bfc1df83fa8dff1bfc74a4ac38876339253ecde514fa379c21e8eb294fb10ec22a8de094434cc40fb498d80a2263248dc0370082338a43dc0310132331228ece6917823d02208c8b9054d0bae17582a687ef47cc2be920485130a9450d92868107020c71641d789364de2041c08314fa384a041cceb1c5a2b3c716828908220f546c68a211772156c34b81d71c360c041fb85711bf6020c6f3887b145237ac48d912a882338b471082890ab6075c70d830107ce37ec0418de726aa14746c641d7873a33aa041c28919d6156c04181c703ae1042510ce2d051233ac2ad80830b3215c41ce8e1a88231ffc6f4428999d62884720408399d62b0c6c6803300a2390c2f78de703ba21ec919876f0eee1dcc3c987570f1a0a0412a87051452104404185250b4a37ac032821d04320b5417382890eb52b3e1d98e389587379c67581dd00a221ec01b81a30ee642ec72185ef158643147104ac395860f547094ac399d60ea47164a7d875233aa518c5cd042128861da8e2c91bb334c53e8dc890df3fcc1d18d608cd319a446e414f829e2542271c1730586138a387cfe91af60e5c80642bf875e3592077c0ef057d0d2e397869c868b1c3c5a681a906960d140f680e08e1f1c3c437483f907e3cf479b86cb1e75280e63985590c32173a352c0270d4918e60c2802701ae18e406b886a92473f747f884431c2118e631c808d24211a0624e868091ab2354518476b851e2882399c73318011da64a08a02878b183c49142238ed2088a043d0af0eee1d5c3b79085007a16ac03583c522fa021c24d876a9583476c9028850957f15745c3474983c21d2255ec55925392aee94987769573168489e800e83c700f40f18a9d0a4a45f255bc555006e07840d2475b9e521d6c79683b51a2d1d6e68b8f290eb64a041524ab590e21d5c3bb924895671dcc85d8f7a93cf) (ReplayFast.packedGroup 6 0x34674783971a0502c690080f501be1814394873520d61a1c46840a180e24a041f2409980e2036c94085970b1a02c41f280f5014205b42da8098814304e407b8027014102c62c98071078e290a050c5390a0e028405380d1038a126404c86a305be0f8a04cc13921261ca4277407181b603d407b8071004e026402b88b88133165c02380db0132025c07b833715ca03d403892810a7202c453680df161241ac1b784b114e10dbe21684ef0a76209204cc0f501ee01c4013866b0132015c0684337866e19721b6c73506790d8602b85cc81b7165c9408ae5004e037c13c91db2402017c06d8b91008e11cc05b802e81b7165c572865d2502165c13c83df067a48041e58729078e0fe41f2802701b613ba1adcb4309dd0d062ff805c867341ac007808d10cd0cde2cb8ae486271a5425c84e1147215e2187c5531ee10bde85e881c85c7009c2e7409b84aa026c2e9414d89da035c19b814c818f02b4063402b80561182135c02b24a10856015881a83ff1b7c36d821481d7067407541e58d7207fc467833b1c6d04866e485f71b9503362718267141d02ee02890d080eb15641878536805700ac03a80bb26aa105205dc12105c6079403a80bb019a15642b886950b3217bc015836f07e60144341842883cb0dfc03a80bb0ae2033423481c70ab21a542cc8051067a2f0439484390d1901d6205841300ea0ebc20a41cf815a10f493341cd91de219a090c413075a01d420a40bb862601d437e841480eb03342ae8b8700570334015807501760a741f540bb86f60dbc05d80cd024202a4057835b146e1aa2090c37b06de02ec066802b00ea0a7c135824503ca153c1bf8c9d0ede1aa43ee812110b60d6a090c4f509ee184a05dc02b00ea03340e680bb07e607941bd84f509e6049c22384d881770fcc0f2843906b61114171802b00ea033430c92650e1100ae1bd81e5007e13d4279836f00560fcc229869d108900ae0f2802b081602ec1d582e2817700ac20580bb0626033419c835b03ca18641b8846324e20f7a05dc39503c900ae066833906b60dec0f2836f0a9e186401f855900561134171869525161b0c36c86dd0dc20a440af826b0a6e048412281cf15560ef42dd836c805703342ac833906b60dec0f2836f0a9e186427c84f50d260db451b9271005602ec86783c90c6a0bdc29b85790ae211d219cc37b03ca110420d87950f7a0d841b741e586f6033420a926d0aba0ce403a840b06ee104c1a0837f002e0e8c17181e5062628041ad83dd07e60f4c1e043dd887a048c27a84f309b220143bc8b7306dd0d0620983b708150ce6066841507ba1574936837b07a601d41f98051004e048c19c83410b3215c42b9831307da0fbc3e2875901090d0606684f509ee13cc339869505c6112426c848f0fe61ff219cc05106de0f4c1f980cd0bde037c1a086950e5e15ac19c4341819a157427a84f30682136426d843d09491a36945835a868303342ae87fb10021f7441383410b9212961ad86c325150f761bd83c186da01441e04341887a106a0e6c29f04d50336066834106de0dec0e6841307ae0f741bf836d16fa428c55b442987ae0db20e6c34106de0fcc0e68429082a1f84223c8010f7a4ab41bf4429819a0dec1f981cd06de0d041ea8b8906d907361b783410d961534066837b08a2115420a80752502102c1ea836d0bee2fb2066c34106de10a41f9837f0486073403a84550246033489a41cd888e0b8c3658699082a07341ad84a5159e0c4a223c4470d1912963658699082a4a0420583a3082510a61a0836f039a0d6c37782e306fe1a6c20a84a500ea02dc376836d0852118c384c3130dfb0e5c209469b87a61bb41b644a5839a0d6c37782e3010213d427b84f306e2115c34d84a510722c4a377c37f0dde1054225803f0a9a3b3c1b946ef87a61aa6354836c839b1bbc20a86a906da07341e983f28d5313e4354837e8ddf00fc5dd468d8d1a1f82376c4f90d530f0c96087d087df13e427b83ee83c719e40f1468d8d1a42ba05fc4a9017d1a763de8123171d1a6e1bd836d082a154c22b86928d3313d4279847108a249da1e0c41300d60f0484c90d08d270f04855912c8d1b1de4402426f89221cc4137468396fa41f432f466180a22f42328c5b90841173602d81b70b990b7e1c683f905bd162633c8589191104360c28027021a1fba327c243052919360b4866106950cf6572860482330cd43768119067a054a323c3350d05190619482a68c77193c32386088c7315448bd461f83ea099c52e461d8026179a30bcd7101062b0c6734345868a18ea30ac345103d15e61a285788b830d142e04575868a15d2300c345122117361a2871681b70d1406d45b5868a1802257c345095d05d61a2817480370d1400d45b3868a28b22a5c3450a95166e1a288c089030d14240457b868a190205cc345017115ae1a285b285fb0d1417e4539868a2252283c34510a910be1a2842e89ff0d143aa42d7868a0b5a253c3450e8d10861a285cc86d30d143774347868a1c22038c34500e10c761a2861c861f0d1430b4307868a1bf216fc34510410a461a2869884e30d1430f4219868a15aa10bc3450a0d02c61a280b0842b0d1427f417b868a05ea0cdc73509be307205fc345017d03f61a287290d661a62076c60326c2009c2c8872f0c0a173c97689d32126272c4cf86450dda))) (q (q (ReplayFast.packedGroup 6 0x1b1a12bc5ab06ca068c31c862f0edd00162aa860f118a127441a883b0fba1de4002841e841b014443a41ff80a221820dfc6510bc505d6723824c82c306ec4d8412d82c2086a08ac5df0259036e66b8cc70482332a068c55110fe1b2c3b640b1a50203fa050c08f041900c601880a101b607b2050c03101fd01c643381ec806300c4050807107c9028605880d1154a03442cb81ff15ca0284038803106da045488c88bf052504562cb81ff00a202c406883fd15ca02842c680270bde30c42d280750e5205d2068c59700a22b9405080b10b1a071c2ab84ab0ee642ec068811503fe0144018800f016206fc12b8e33061223fa12bd37b016106fe08a8051177e02c208ac1ff016200c40078071022a38ec6bd8f7d0e924124184870e822b01440e380b109561dcc85d85570b2e2b94050858d01a305d401385ef0d861ca403a85a50b89028602880b1022a2a942f78031016204540df80d1066e165c48b8071014200e412b87bb21761464923425786e60c3c13b8a691d3d02862f780b1022a06fc03880a081a317bc0588115037e01c406883970143341428c88290f7e42840508cd881a300c408a80d0837f0454058807119fe0ea475341158162071c5e081ff022a00c448b80b100e2164c2c685b7038e12ac3b990bb0bde0ad42e3411580e204540df80a11c7506fe0e380b109561ddc3df8045061e045403880a1010504560e380b100e200c42738bc0816301c401881c701623a3c6a781ff1c22045448b8ff1116e242a08ac0b1006207fc708859706da2b9402880711fd23a3c0e381bf1e32045424c843d1fba119414941bf8b2e01c42c9858d004e186c29b81bf18c107fe03880a0816301c405880a1814207b20b6c6cb13fd02c612b80310162245c0288071038e17bc1ed83e5051207fc3b9878d217605b412387d504aa0a020b6c0510b9205b47f58aff1f150a260188071004e02c44aa8e8d11d63a4436589ee84af00c4058891700a201c40e385ef058a20ac3bc879103fe395c144828104ae3922144c03100e2071c02880b1122e17bc162882b0ef207fc7468e910d9623ac413882d07b6164c2c68027051214dc305863e858b312c2e48efd0d963be2144c5a50792171c900882b0ef207fc45540b180e200c41f2859715ca02c40ba41ff83464b9c01b8cde837f0a6c178419f8eea14943a141758b26165c945803102ea318406f873506ae0ce20b6c6cb0da23e4209cc0371b4d04de16c8fd680e3165c1b68031026e424c3948597093203a40078071223e21ac8b584ee826f165c92684990062164c2c68027026e2a8433890a7058a1a8c51a898f084a108c2548bf711c61adc272848300e224f4569879700e600bc4fb8904826f02c4018917f01be165c24c80e90b26163400780712402447c83584ef251628cc2118289026d02c639485970679018e1528321068d00c62c9806301620f6451d8030816305b409c8063a6aa037c03181bf0162164c2cb858d038e17bc02881ff19fe35a466a846d06da1694440888d033e4da495e41ff8162018c0df92810b26165c2c68301198a037c0e3836d033e371c7538fff16e6014c55d419f80a20f84440824d22564b740cf906a80c706fc940859307b20f4c1bb8013222633140e385ef00c6014416f85ab03fe33dc2368cce85bf014406f85930b2e16340e380270bde334467c855108da2b941b6833d25e6169424c906b0e52047c29b88e30526150427741ff90ee331c1f48cfa80c7331406f85930b2e16340e385ef00a22b941b6906b052607fc02980630e961d143a98771073a0b7c2d590df0e0a366216fcdc116e63a820ffc5ef03fe3a4c38282b58b4a238c15241ff80a216ac3828d970dce3a7a0dfc5930b2e07fc1bb80df0026444c0df41ff8b260ddc0099113250207fc6748e19073a38aa0ffd3552502331405881c703fe4d540588597038e0144572836d0932119414990591baa3b141e98ab520490a4e2c98597004e1704394928a83ff0a4c0ff8d7b19ae340c1e985550e9e358a149d00d1b7e3a741e985550e9e3fda0ffc05300c61d143b8887f073a3aaa0cfc42309310266020809882db164c5c3413987c20f2c01840b18162164c2cb935506ee004c00a81390df21cd4018911320d504e626080b10b260ddc00986050b2e1c1c37d85df1812307483540b189824a042c985970b1a009c9aa8377002e04e44aa80b1033e2b940b6419f8982164c2cb858d004e1cd41f0849902a20f34211853682db12bc2a584a7097a119425941398b260ddc00b85970b1a009c6148a032516119439481ff0a8502c626090f31516117a04cc87f0eee35f43b787dd061a0ad4266909e806304e42ef92810b2e00c424c846310d6100a018d2810b2616340188099228e177c8bf802701620f841e485370cd221440f640b187a602c2018d0930e5204e42ef917f01be4a042c98597038e17bc5ad8ba5093241ac018919703da21ac074868706b62e5c8b5825502a20144140878f0f161d343ab8771033e36749358cfe8133424c3948737027245fc06f92810b26165c2c681c70bde026412a894322f2100489583d3198a189c14991ed043e1fdc0b684c3120629f20b6c47902a2232446f4099a502164c2c6917f01be0264058c86b15f502663ea912b0b7624c431340718b2e2b9406d92810142026403885970161) (ReplayFast.packedGroup 6 0x13a2221cba902a5110681b889712d110a64f689cd059e25da212d14d2196454220fc41f12b1108e9808994863301444ca8a5d06b2484c18c835d142a25449748aaf130d107e3f58964883700c48d181d08713191c13a400980123ab20d6d03f1dc606b478543878bee01444ca42dd8d3e25fa145c5511ca108261c383890a6a311a045c0d7011506b62d68939035a208a077c31f05162e4c10480ef008e045c29085f083d707ac0ef8d0282930b747d4410d856a084207dd30b0c0d024606b818501f60434048814884d7410480e8ead04d6373220bd0fb060d00be01781b30e49053e040814e882b004c35641d180620742209c55115b1064e0098ad48023064c008440b80a2222a1ffc0370cc104e60228138845f08bc3c043fd8e4e1b8a1fcc47908cd0fde579815282332f9c337811887eb09340a9423f88860d4a06dc0db14c2090c11f8d3e85df28ec17743f38aaa154482041fd9dc23c240fe901a87df4c3c18f87e487db006400a80131171086e00a836d04350fae028899687d31cc42ca821709f50f8e1f18045007a36e21f1c66d1d0d0f7601383fe834f2a3c0a9407d8aba186c171403f9a36003c2b98275043e00fc6648d2b00fa091c68c8cf1034e346c02285ef1a5a1b3486c873c80fb343403e8274834f094447c803280fb087c68d85ef19e2011432d403f88de02041298d1b19e200fc6958d1b0aae087c00785730bde0cd418f92a7034e0a543b985ab2176347c2e48bf123a6059c1288d2d118e1b2c5198d2680f301e403e817a879f01444c243cb80a2264a1e4c697059a1a3c26243c595c624da0a7c0c50982048c0a741d9878a21fa005c7930ef60aac0ec8b31001606ba1e0c5590641016623192cb0952498c02c8538877b07dc0188695076715649a440fd8d2a09440ea8b0f01fa16821bfc57108c6498c1c3801f222e14b4310883d10da10821bdc69504a215c42b7849f246a41aa1b7c57125b109962b88320841b342c3e18aac82d701fc95e4033806634920b1d2ed13b900ce51380331eee3d8c1ea8f5f0b56105c735403380a239ac6d8803302d63dd41e78f770aa2289c0b181c716e61dcc7b190bb14524a641ce8ef11ebe3d4c2b8832109023de410683d31ee505ae2bf8a7482c734944788a751ec60e747a98a172286045423540e38ae60c8202dc0e301ea03a402d926125022522071c573159a03fc132816b0062038c073817302c60664152836f0d2e07d4166834686df0a9451c834514de286c30f42658ab205ac2b98acd006205cc1908b9906dd05ae2b98acd02d6058c0738601006205cc0cc82650ab2182429d832d0b3109962b98acd02d6058c07386010062038c074805b06f649841bf80ff092e1a5c152826504c217ac12689dd26aa4bfa1bfc0e301ea240406c878486f715cc56680e701c60dec0188a390bd90dee2b980e900b603d493083210ab624a41e7436f83ea13fc30f413b8136099a099c133027605ea15bc04507f9010e0218041056d0db6299852b064104de09b86c4852343d41484365885632bc943435b88420a44190434b84a6054a1a4cbeb10fd026644b8e3f14aa17dc820809920550cf612381528673389c7b290271ad240dc1a4903a866f01041208b62845b08b432d433192ba132c26a84c88507128453182828643167c0188598861b0c3413a855b26910c369aa8252851b0a3415243018aaa153475e42f1a40a14f216fcb9703d9073e2aa81ce85bb3e9c3658fa2859b23f421042c9a3b607b2162c05104e317e44ca400994fe3734986803d207e15943bb874d0eae37346b790d10012255a0b3c031042209c43a087350df200c409682c5027e423c83991fb02cd0b162f09203004e04fc07f914f040a22e2138c031025a178413883cf227a043a138c7410e6e00c409685e1042204fc8a7820501fe009c46c84a1240622e2132c27113920a5a096c0290b1604b4333834b0902234a096c0290b22162c01885e1004e09942408ae10d76081c09642b3892a445a141c97f13ae0b244e0426b8aa2090c54f40679bde0acc6f6826b0ab6019c5c38d8480cf336c6eb80670aa237e2033c1dd00a200cc330839d0e9e1ddc3b987570fb61e3485d8df90bf243446e785c70b920a0c1d980670b4e05fc18892c5109a0fd420742b38752336a13ac03102a509b62b8825084d7336c6fb83b51bdd094655e803108d1054e0a98b9900a225ac15985ef04ea09543eb826d02a601444c9848d0b0601441288985059a0cc41ac884724262664408893712a1094602888730e360d6412892131332261c8f18951020e24dc0ae82dd09d6202431586310be617e413586550f510ace0288995249a054a136c35d02a5079624a80a2825b1cbc2c8858b0e02099428085b90259054e1368da102a622f439a8ab122fe01444408a1323da10041e381e5267a13ba0f2cda1117a1cd40a9805104da2204053914723e6481430182b305be167c2ad855903ea0f942a3898d0b6e0b140f242df80a20fdc44042b39b424d8413641539b4222f439a8ab101be09b49b082df0afe17bc028821103ce11e45298a5f14b6128c40688430566293c0a988630bad0b7e3018da085b31a2c2b58074826f04dc1d48764858b498c231801f0a961a5c24c41b7a0721b3481d40ef836e03ba15ac0310c050a4e47e91028513220c4bd42778876)) (q (ReplayFast.packedGroup 6 0x2e2a4867900163b6422e8ed6801719e42a4800b014e20d436582772055001e0cb8edd1eca40dc7918301204e40e480b85690c220d9c40985ab1915000601581e7250200047348ea91c96398433c800b05561f8a000d28100aa000401e8daf1b4636a46e482ab000e1df40d740558aaa065c94080551e4a3b1c7888da90ad219e492b852d1e4e090c0f186cb1e460f4c78e808704ae137c892812c80ab15540d2876f250204d4308928100aa3b346d78f671ed215a4121875f1eba0f4c7b285f710f901562aa81a50ede1e4c3bd813b1dbe0aac409805520522b3c800413b8c2215540d287770eae1dbc33c800b153a368c77086cb04863b741e988711dad04d68188edb001600ca096c5550c7a0692057c5ad039d024e34586450126138c09d40a78c22002c626402b8286029c10781470ae202bc0968559026a16840159201144a2404134402b814e050c0a38571041e02bc09681350b423f542ac8fd70a5a00ac2e182050146284c8f98a110802426c399805714961b2c7e892b113ee26c209ac147041e02bc0b3412d8b3a04b419040af841e00ac0a185c3040a028c053814704da118c7e6813514260e141548e871fae3514028803703ba15540d1876f0f2602bc0cc884b1c11066606c819c815f3f5c3078f17015e0a1a09ac143041e028c2318fcd0056170c1018205014e35140a3857100a248049b4838b1da605a400f841503a63f5414b8f411d0e3c5c1558340814f050c164820f005608d48a38205040e17ac0538143028e35140f68e8703320ffc3b787dd0ae2009c22d80751fae08e45368135016a02dc0598f171f9a497c21a85391f9d04d60f6820f005608d48a38205028608e453680a9028e3a1c2b880270bd6081c03a8fd7038e0144704884b11263f341848134847300ac1f689f6846b050c90081ec841f083c0a381431e8207a4018802b03da2e5c1548e8703b606646a283ff0eea1e84168834f1f0e0cd4407831f1372009c13e841f05a619cc2b882c90782236c7ea8fd723b219ec365820083d3468c56d41478c063f4c7a081e903ee051a119c9bb07bd08a618d8934841f2bcc015417b836205aa0a3cb0d12f9050e7438f4103b62f547db8d4504f2014c0668fd70aaa1422015c23902a63a1c7ea855102863bdc0bd8d45041e1dcc85d8051006226549488a5d06ba4ba40158fd109a608a2015c17b02a600c452e81431dee3a1c6a2820f0eee1d5c01b80510056047c8859273028e36e2015c05102a600c44ca817b049e29741ae92e91d0e3f542a88f411a8a083c3b990bb02863bdc94885f30afe30bc4a88cc1101a2024421818b247a08cc5cc8235053e11e41f58fd70cea00aa0a1c17b0faa093c2b9815300620f7c03983db14ba050c0c58a44841f0ffc0ccc5511fa905ee6a2817b1f6e014c74381f50332099c0b2817310d61a1c4f280cf1b710666127815303660664107824f02a635140bd8fb700a63a1c018819903ea033c6dc853f174603fc29583c9144105ee1278153036606640fa817b02ca099c4df820f841e0a4645c8a1b04a3033407f417b849e054c0d9819904a205ec1b7829103ea099c200807f05fa0fb407f417b84a2093c0a981b3033205ec14891ed1622045a148d201049d094612781530366029c889424f83da054a11ccfd51fa6180c1c34229a4262542100c1810789073e1148200838b073c71441458ada07ca09acb2708be3f5c2278e08822b0a442ce40fd806203340078167141d010e0218dda819b1a542ac80cd00624d22066c5590d2a03f455c408581be033201dc13524da019c6908145043e15640e28cc90076349c09180850eb220ac69585f90b921b0c08a869525160dea08acd21038a04d40a2803b07c234ac2fc821f199249b40338d27024602143a887d9004e00cc2828399081e34741f3857104ca1a443e682d9022a27720e2d35502690516695815300620b1469040fda3620dec00b80fc826b346c69083a5072200cc1368d1c807700ec69081350bf234aa09ac1c5026904f61c888c70066016468e41359a360144696813500ce397c6784135847200c401f800f02a6119c0a285b5027a04d4127825f0b6508e668d83a5072200cc68e8059118e27aa0e2cd1b004e071418982510ae6003a0e2c3a5006500ee6908d2b0bf20144664855b07a6290c68f8067007624942a88cf083631e5c12641198cce443a02bc5730712015c2ad8a3d0dee0c8202bc38908d6015c08c81b113c2170c10382390a5a11ca08cc05708d60cd45cb822304a6092c1b683ef17f5015e235846f00ae0cd4111825304960db408c8bfa80af11bc2358573038a015c19a88ab038e245c10f83890d86088c47382fb04a6092c1b6840317f6068416a83270eea1eac18a89dd069e4bfa237c38908d606c44f0846f147211ce19a8a4088df1bdc235c46b0f5a0cd437483d704a511ae1c482790ffe168497a8927267e0cd435a86b3054e0a8c05a8469231203643164469803a015c08e853888cf15cc0188acc81bb027c09b80dd08cb115c48d44618b2a2cea0e7cea9207e40a40e790368413118c10441978322065c730445f943e2c9a132c55b04c9101635886af0bc61e9203ac0750d220f02171d13d221e1cbc3b582e30d9101de03b807f0809114e70a8e290746338a226c1dd0bf911268208dcd1d5a206480e4447866a) (ReplayFast.packedGroup 6 0xa453b816303ce0a8491d80e5043e0bbc11540e58f6e114c21e80ad11260b02063c4950052145c38386fb0e064c2c2ba8c290976031c0b1815b02a21eda063d30b0e061bec01392050c861e240a28151039605bc3db40c38112012c07f8087019a0a92044d16d010e454c01483710ce602241bb91b10a521514296930b0d3e12540638025003e0e34061816303ce065c81b8f6520763a9c7ff80071e46389c81c887f06c6159c30880410ede162440b85bf1539030e1c6802708064c441e384271172030a063c69f092a4c2c014851706e219cc15980b902c62b040e581f302dd02e60f38007018d0226043802923620ff498591b10052145c1b88027054a034c06b800702a2058c3e79070810f00a428b8371010e035c05a829d24ae4a04044852d16761e941fe82b302a212dc1e38163000d0226043804b016a00a428b8371004e495c9408b3b25661254483800702c605bc48489fa810f00a401380f92252052c01480ff092a10ac4359129210e03ec04485170226021c05c8125022a0bac07241258672241c0b740e58ab61a5c46b835a817321ac84380f901ca00a407f8495085644a407d8113011219cc0e388b1018e058c9028600810f21ac05c80890052021a089c0b9011200a428b808702a103ee25d92390c460d12063ce2720763a9c813855503b1022607f8495085600a428b8027019a46c42ae861b157e0a6c07c90870026005c4ef886b052e192c91c8151120e02240b1816f116224fa044ce27206e3a9c8138125018d021e9ad908722b1018e2aa828a805300a4031869f00fb49b407f4063816200a61ec8027092a00a48b692810026005443583d30bce018c03e85e100620fd41488db280fb08c40f6817503e9018e014928122da004c8948017002a1a5c066855b0d1e125c1ec8027084201f4043857304321adc2778185113a421c031408790d607b44a6816917321af495e81a680fb45fc2104029892a00a403e886b036e4c2c8d883d30c3901f692b926d0a520f4c98593108053125c1ec802900fa0f4c043407d8052125453b80890dfd00a624b802702c61cbc014860725fa03ec03e85db2362157408980130f120514451408987b2125453b80891b7a0e8c6694089892e0f6424a8a7707a606b404440879b9240f480c80871d5106de1e9907b262221ac2949256835b090c0d641af86e2001a0d0c335154e18ea0cec01f0f0a394c0c94177819a3ab2043c243010d051e2328136824f00ac21c8451067640b4932813682433fec21f9004823f08f41d48236822b156c2d086970229006600c853106ed02fe2c7869e80d71b2c4834069a43602fc216405d83d648b201bc5810b0a25fa005c39f07f23ad2004cfa50d9a40fa003c0010056079c93680072502495c29485450a5a00dc004813507b20f4c9048069026a1b347568dcd203a09ac02e803d010e047c185876f0ee608bc28884df210a3c2c89283c3205a0f9c8d6875b252a10bc52440098056079c000928100120f64904806b033a00ac0f3800124da00241ec920900d60f4c00592570a8a4a0402e87732176172c29285ab1386406433c8f5c80d70f641e9928100d3372c755903d203601ac0bb4009806e49b40a383e124120484004904120723aac23b81270eea221c3d58069062e3c2416a8253221900260a39209006e4a04004819d9d52180c1298386801349b40909281001227fc8be852524ae15144e1928114a2049c9794121a50236646e5812113fd051e0a38007250240f481c8eab24da410401b92570a8a01440d08775105a23148158acf0111051e00383d524da00dc92b85452502051c756805107aa3a8475386eb104e20b40ce8ea3087646720ced2811d522b3c37f4147848201744ff87732176172c2d585f7203100de9408d351f4a39e47d386370ee642ec01b81471b6a0f547bd8f9c828f3e9c121822713fd00de73c926d1a6a4a047d286370eee1d5c01b8fa71f521b2c7d183d907a636d490490df1f39002e8208dcd203a27cc7564007a4da001c940800a826b22140db4007a4da4a040a38134800300ac0f380070001051e339819c800f051c9368007206a4a04819903112be3a9414c8f210c2206bc6e2873f16e506be752903307b240bc3658051138506b616088dd010e21bc80c4007a4ae14b40038299223a429c56780b7250207dc465815306520acc141400780a24a0430192570a8a49b40d683d907aa0a640fb897d0f5a295477a87b7034200dc3b787dd1492001c1d18f252052406421d8b76835b4a0492b854524da00240d692810c060f4c0fb897d0f5a42042fb8a72835b014430181f7088225f47c0812114aa25dc979843b09aa40a40f1902a800f400c7ff80071ff5051e0a3867308f249b40cec0e312bd051e0a3812d01c7156c0714147a4da11e40a1d2810d3d04ee2ad8320826b1a7c096c1f712fd00060f3802b2502000423c926d0015029e0f885f712f9015630181f11dea25f2005c69f12be07bc4bf400180560004940926d208200240f7833d0359001e21d887880030a640159281009600040038055001600ca02acb21016e050433581f30652180c50c400b8c523b6c4af8f211d4a04d43cf8c98800f4a040cb83d907aa001c0058f671dbe3c948149019055610ec340400b80aa002c7638f1f1e4e06e478e40559d9a3d847b481b91eb9)))) (q (q (q (ReplayFast.packedGroup 6 0x2be055804500ca0274123821f0bde35b432d8d12815b0f64015406581560194301809d043e17bc0088017003200f41f9802b03ce00040d18e2b0ee642ec86283d31c3902ae032809d1bbe00041b880ab001a243c15a83f4815701946ef80011d56027412383d71cb20dc404e82b5043e17bc0568ea080cb031404e82b5043e17bc0328247006a0f641eb802b01563aac7508e59015b1dfc12a89f9234622aa055c02b013a087c2f78e5f015635b41168d12815700ac2ab8603013a087c2f783ff0ee642ec0369041019a1e6a032c603013a087c008801700ca3aac8208019100e00ac3bb83d30eae21c480d4065a0be180c00b800d002202742f780ab0056079c1e98449015a11b45b985a50b561ddc6b087570176019495e40ad8a9a417c008809d043e17bc4928ea08157180c00b800d0022027410f85ef06e200641ef8ead08ae11fc23e85a502d63962054c135029101b686284131e0500661b8800d0032180c0188017026e468c0074019856a180c1b88019001a0dc400791a30c5217bc00892ff0f3a20f412192a700da07844bf863313fd00369b08603013a087c00680e3250222d204ec2750c0501c617a8a56801b09d48e88741211a1cd401580170062006441e806d072e004408183e30bde01c495383731156299475587b915220c248ed847f0f821f74751845b0a4a003420e407187ca00ac00b88d111ee4da4090406d87c600ac2f78d6d19f635bc14a92a71cbe16ac21f845119c635846b292b11ad100669b08031001e16448bf82e2802f00c40a982530536033406f80b101f90046008809d1b31004659580191b9a005c6e585ef1b3200441b884ab0ee642ec32f8dc100da3724066803107ea059c0bd815280db364400b401999a600446cc8019255e00442268d988033334c314801700220dc422583831b8a003c1cb83091b79005e6d78019002236642ab837107c601b40e38017034a1dd43d080711b920b1c1ca82d31b7a0aa445d401999a600446cc855706e20f8c03681c7002e06943ba882d072e0eb46de8dc50152006423182c8815300446cc855706e20f8c03681c7002e37340d287770f7e0eb46e283971b7a02a43ba882d00e219cc51c80ab1b1649946e189670d8624b2055d0a1002102a60088d990aae0dc41f1806d038e0d340d287750f420b44154807119a60e5c16f8dbc80db005c6e68071002236641b883e31b9601b4120873d0d9a1dd43b987ab217643fc6e080e1069a0c5416a8bf107e901b6038801106e236d4070815304520fd200bc06d002d02760ed8dae80e3014c00bc0171b8901b60088371019a4be2029c06d03ca014c036cdbd00220e5c669405380a600441b885a125f1014e02880111b32155c1b883e3038e068c3b787dd0146116c23192f91b8600441b880cd1b9a0e0c029809d24be362c14c8da8802f005c66940539b9636d4366801124120dc41f18d990e7a1dcc85d90ff1b82155c3ba882d12ce370c3bb8d7d0ede1e4c0af825307ca07d45518da90ff202bc6c58da507da02dc3ea807f005d00666e6801106e2370c1c186c6802f0eb4008c0111b8a004c6e680170cf636ba00bcdcb000e362c0098dcd03ce366443f87771afa00446e2844f251202ac6d4800d0eea20b43b790850eba370c6dc851f0d96371c1e98dc103ae0302009cdb9000e362c0088dc503ce36640098daf081602a40898775086e1e846e18cd30c320e846de82650ae219cc34886f505a617644a6857b055201c2009cdc9002237141db8cd28023001c00880cd11ba362c0088db92362005c5008dc3015a03346e481151b3100466cc8dcd03ce36e40088dc300324a046c5818717fe21fa008cdcd0022004a00ccdcd002703446e440119b7237342aa819103ce4a046c581871b96004409d8561019611546e383d31b822cac12b40119b724a046e681e71b1621fc3b7916d002e1dd441680110c4a0aca008ccd322da004c9318dbd00a60d8c3c9801500324a040c38d8b0aaa06446d480ab0c22364c90e8dcb0e76217c16a82a91b8e0f4c6e085ab00da00446d28da301c64d9c40a8697063a06fa065c0071b1637346dc80d11b9245b400b81e710fe29343bb8d7d0aaa1dd441680cb1b86049421591171b5214d492a8673027504960038d8b1b9a079c2aa845b024a10c46d4412583ce001c6c5887f0ede36e452687771afa15543ba882d0196370c0688dc91b96334c8b6801324c636f4029855b10061d3484280c1093604946e083d3079a371c47186cb06920e045f284dd0ae6147c30690b3213a368a092c49b1b964de4006926681a3372c09281e7000e362c43f8db90eea20b43b990bb1ef637041e98dc70d960d2428f85250b020342092c0071b1636e422a8dc71b96079c43f83d31566370208acdb90226079c52687c90ee642ec2bf88dd2362005c5008dc3087a371c1e98dc11ef6372a054c0ad0152370c08a8dc5019a118c46e4115818a11e407f411383ce014444940a9815202b46148dc281f7156c17783770842086a07cc6ab07e103960e885a081932f3c0038452818f048c22a80c910fd030e0fb820d02dd02266118432810f012c07b926d0285012e04380290112004c00b804b009203e44ef80c3054a454c07f886b2252031c24a80290a2e30a4072840320e2476c4588d0b0c9605bc0a8844081cb03fc16b855d092a) (ReplayFast.packedGroup 6 0x91c06e804b02c603dc5ea80c9077e2f3c1608053155a0a9401480c7085602e206ec0550d3e125417640a5892a028c034804b030a1ecc2ea409b84ce0594025406184060c7c4a291b90aed012e24a804b01462f5202ac15300aa018414c824b00aa018414c829d02a601a41028203033210540b48a4080c3054c030809b048e0a9c3258156813701540a98bf502a62ea402a806126aa451c03485c3013609bc03480230856037204dc05113ba04dc455802b1cbe246a030c153231a01a4976815317520184153833514960c94124809b12fa25c44a78b3f12f5026e03492ed02a62ea403082a7066a292c192824901361da413f8959167e271204dc06902a62ea403082a7066a292c17f8325049201541428965138e27540bf86ab05c21e9c4088153175201a407f8479092e008c96b876880c301a42ac80cd0c8a026c3ff810e80ab018402a82a480c3018402ac559019a191402a809b021d01860a980a500c20fb40348ba904aa19cc02882a326aa0c7c1998b21228e454c06980231166246437d8901071e4d9c418846902d2058c24d9117026e22ac77f8127000e06540ac879907ae404a052c64b06bd0186034808702a6094c14f824d040a0fb405291f301a61b5445780610b7a2402052c153049a08140fc908d04920fb45d480690ae6058428a825f26ce41cc67680f3014a040429c859b084212d41ef40a5804603140be818d01ee029446c876908f6273c13f89f4814b292c4b88433122a253a042d2f712a501a639780010e82424c0348b9901da09cc4d0840700f34bb44d4406980021cbc84992ed12e901961b280c107aa45da023c3d316bd009606c862d004a03aa010c031250203d407b800f004202940e8841b00be1fb40654021808e00840189281001e15cc07b80f501a603642e8836d0a720f7c03c83d0808f035c335924d00ca023c023802100624a04007857301ee03d4066800101a6032c53685d10a0e074404282a3125e00c441e80cd0b36066c24c85a312ea1f2c44d82cf00d102162b9803105322c84097914f24620212034c83f00d22902010c0312502003c07b80d70d2e16443a085b3231200841714043856e04e402141218e563c3a013c0270bc9046601388e080eb009c03a4117804e121a08ac027080900be013802e8227009c4864061804e0182077c02701dd043601383e88207009c14940fd804e0b32078c0271295036e013811681a3009c20840cb804e22e205dc0270cc902de01384be815f009c19640ad804e178a055c0270d6d02a601380f08127009c324408b804e0eea044c0270431020e013853680db070c33885f0808b057c0454011808a1b2c228801080ab01542b9809280ab0464507403599e6346401a8d2f00aa34d40368d41019a22a2036c1db006a34bc02a85630896114421f845705f634e469d8d3700b22b5a01acd3f00da332c02a8d350486020c01a8d4081070334129810d04e100d60368ccb048600f40418ad7100e4a6401a891e81074a0402a406d9a7e014469a85f90aa201541ea8d33218a20ac3bc8d1903b64a048ad8ad680ab00b4036808303be34d48278055043e34fc2fa83b10baa0f6455f83091a7635042938d368107094c036c603005a0e1c69f403581b600d466540658712180a01cc3d31a3d00d6129814e805b3ecc01686031a7a39fc0288227132a1c1412985ab07aa3e7a016cf8d1a79006611d82dc802f02d4536401185ee2112006cb25087e115c711400183ce0004301809d056a009c1c4800d019a07548bf824b0b16085c2bd894a801b003400082a6801b000404e8253002206bc301800d019a040c04e82b50056000410f80171056209c3bc882d095639e475686cd12ce22ac1bf8ea2802f000404e821f0bde197c2e480a907ae00b2008c09d056a180c00680cd035e00ac10f8eab20822f043ce843f06fe40aa006c1af0f3606bc015800d07ae027410f85ef0022197c415877909562992008d015075a3582006c1af0056003481783ad1ad100360068035002e079c2608001003202a4374833b00210066000809d03ce00342608603056a03348bf938111e6025c219401783ce0dc400684c10002180c04e82b5043e009c023870d002e03342ac917f04962b741ed938102ce23cc2dd828903d22fc404b8689099e470c4f4851d24720d3c46a4017801a079c2608001013a0ad437480970111004615a8a82801b027412980018c06027410f85ef00ca00e40088017001a3aac7538cfb1d5a226428c88290eae1efc18781ff000100363018039002e004404e821f00320fcc0f387110eee1d5c00688610001003604e821f007200440f38603002e0fcc3888773217601942f79039218a405c01c800d013a0ad449083f4807300e401a806500da40e46b68603013a087c0ee83ad178240cc22880cd208101b601a8039008a027412380650c06087c2f7806d0106344c0ee83ad10fa3c140668f0a81070114301809d043e17bc2d6847d0e0a0ac42228d6f019a359a036cd6900da3c1a01cc035013a091c0328eab1d4e39642d68eab06e2180c2f78cfb00720ac40bb8a6480db16b4382403580564d543014001813a000401a81e700ca087c2f78e271bbe38ac43e808280cb0194056809d00ca091c0558557015e0ffc3b78773210642ec1eb855706e2027415a821f0bde01b43ce87ad03f9)) (q (ReplayFast.packedGroup 6 0xe615a81c080430ad402580210c0603340b34035856a474c0254021856a012c301816700420ad40a9804b10d622248a74031849a006a002c4471259000e6908d2b01ce33c401f8d1b0076000c6649281007234b450e8d271a56019c22a8030800700fc68d8039007634b450e8d2b000a000c59083d500ce347c020805117d1001601f8d1b000a33249aa80e71a5500166788d2b1a1a16b401c8005007634b450e917c800b33c401e8d2b1a1a16b469485f50c9d000e0748d2d1a56016468f85ab0072349c01a86d119e20cdc12087e700ce00145f488231a46000c84281d70a2503a6695803b01cf34a42fa80a783ee016e5f7896880b300d401c8d27007e346c695805900ce0f54664805b1a5217d44c5405b807e4a0468d4059807e346c02c8d2900760f5401a8d2d1a5600e46938cc9048a142a02cc0350072349c01f8d1b1a5617d41ea898b199100e601f8d1b07b233c4664803f1a3634ac2788038807f34ac1b8805901d2349c678823d007e039c02d405999e2029c01a8241254e01640748d2706e2114422284391a5a00cc691803b145e2b7a053c05919e203a469383711642343413d80111a5a00ec69480a717de2f041d5843915be00cc1848d2281d334841b880e901d6047c47d40e987ae347c69080e901d734841b8805900b60e9c314844b027a34a202dc37100b501661b8805100ce33c468d80591cbe34b2074c2af0a35039e22880e6814f003c6948d0b014d039e0e48bc080b734b402cc03b095900fe6648cf1047a0164009804b02a6094c126825f095a33c468d803b00b634b472f8067026600fc2d040599a36071c5b98bc10eee1efc256803b1a5a231c85084710896019c693803300b20b92072c0e1066a006a070c0130c96088a02ac31f00a903764a0897a81b70c2c07c40c7803a105200fc01f032502de0098a0881670df402540998afe0262002c43b00090226326883c810f004c291407783660d82018c551215e067c8be402f813a297200dc0c702a60144018899500360d7491e818b21de0d645cc8713005e01dc1f592e9142a1b94246803324261bc418c8951015217cc287833f0d5605744048675042901de017801b031604040a9801b005e0d740c5803103ea05cc074826701fe0fb435280a300ee01a2017c1f5005e021c4568266810f033423c815300360d640c5835d00a200c44ca92e9142a484c3788951016e134c49b880910161e8c3b0808701121164054c051130d022691e82ff0316031409481050c01021e87786f9247a039c47a82c2805f006c0c586f10036062c0fa8153010e0fb407a861506d2034c0174087803629ec06682a500362e640c5886b02a600c451c8344803701440a980310afe07d452e80890c3e25841348087079e06a40d98479019a01ec152801b08420a9c53582ff02aa262203dc3ed01ae14e403d80b30152036c08e408982a600c44568a5c810f054c018861f14ba07d413480ff0b5e035c1f681b3036a021c070859509022b8406e80e51162198c1f28ad101122342072c15303ea00c452e826901fe06d4043827881c3054c0188a5d03ea09a40da80ff010e014406b89510366258413c815300620f3c535865900a215fc45888db07961b94448931a81bb063408682130d49021e043813a818f07dc0a940b980561f4c179843f057d02de0c08992815f036402640a58212487c4b1409b941610244f1409182a20c145034083816e13ba035c147005501a64ee800706e209e2013c5e9004d018656e819880bb0ef407f40558de6082c041405380261682025c04b247a004c02a804b02a6038402980cd061a0db4007910f23122e3492c405380aa03841c480530096004c02e85a900c209941954061809607a41c9405d809602440a9405380aa014c139805d15ea01841c489d880c3012c0a9804500a609cc009805d13ae1c540308289091a017402982730026275c38a80610512256449b88090f0e0154009806901c60722034c05d15ea014c13980550096004c0a9800f03d206a412581f904ba03944e5406180ba2bd402982730026275c02a857f11b6063427e8485035626cc843802110d1017602a804b00261c342d0405580aa012c5f7923d12e501561a681fa80a7004c4d6896d0096054c029870d133e015411089af0b0e00b43fb831112a5015600989ad12da012c029870d133e0b3c1c489af0392468c2b980e3111e0f04453405387ee0382025c05312da014c0a983330652253c4b9817f002625fc38f833513020c7c4b882ff00961ebc4278ffd01f210a2025c01312fe1e8c0258d5b0ca61964142919712dd014e0a9832900a6054c19a831f06660bfc0098953133e26bc4ce89ad059e4bdc3d8883701f2268a029c153066a0c7c19982ff002609cc4ec8959138a275c38a805309fa195c025884f01f22bda029c2730026275c0a9833513b21c5418f89c50666256417f893301f2215c427881100960d4432c8289155226ca025c6ab06861e8c10a82592365004e0a9806900262ea4070402990ba01ac02e401382a6004c8a391f300a6284c10381bd015d004e02a80130d4200a409f920104d100a602a806917aa021c07f401380a6015403484950096028c0b1818517aa03245e78aad157e00a400987b70246253a029c05500d219cc0a987a526161a7c22189b7092a028c030809b014a) (ReplayFast.packedGroup 6 0x48d41a68058806b01241a680348093012403c814d0105012603c8081009228c404389af09a6254a043c0810092012c04389a702360c7c1058a23015a07da043c079030600842068a99101620dc3b088090fea020451889a3135e254c043823f13a1021e4d784c712a5020603c80e500f501f619a807c80f7015c02c807b0106008402b921f0102254c20686d681071fdc03dc07b00ae069a040c0af0106021c03d8ac50e721a9c0404087810648d40368ac4810702bc5d480a881030144549407d81c201b203dc073004a0162039caf306b200940288a9a80db26b401289af091a01b439686a7009101b64cf814d12a6008438d804b00a2260c4de808100e62674077899b0cb20b2c4d1858100d901ce181810701aa268a012c025009301444c14025804a1fdc4a9402580e62bcc024802480e706040c18953065e267a023c05115290096025802f006a134c361807b07f620340578843063e094c0778047013a123432c810b0e3a1604012405795e6006a024c40d004100c612a8bf0802b00542ad808b03da004a00ad2810ab60dc42bf80510ae6038c02b803106f2476c0588479019a1a5c24882a5054e0a1417f801500fa07d41dc80fd06b61f1c05480ab0f463db44c840158ab6038c0588377002a4a0406682a50002015c2b9807305ce012440a842080e700041264031a50202c406682a7000200c40fa831f049a0bc404340318ab6038c0669281054a000434b80570ae603f41ad80490061008e06580fe800b006c5798023000a07da011c01d00ca012c23c80c500e6272406b800f17de008c4bd897109a21092039c04b003a48d40338065009e031406b88ad11b6003c5f7802300ee14e40bf8311014625e426a810502521d8c297406f80a2218c3fb885280db1224580835080cb004c0088bef12e500a63398028809304542dc80ab0d8100ce1748306800f0dc401980068053161c01b401f97aa0334873400980e6023c037808280034d5400083d507b201241b891b1000e00241528b8708560194060852922ee4a1c0fb81530096023c063806c8013001c0f381c5148e0264053400180024d541ea80b6800301441ea83d9031e002401784010001002655f83d9031e48d41ea801f019e01fc004935500520f6406483b50186082430b40c3a6aa0f6406140cf970e14a41ec83d5019d00a69aa83d5005202da00fc01f08020162014c1f707b20f5400d8247157e48d40c780090096019c12a80df0052028a06fc051136a29542fd85f9024238fa064c0c90a19033e2498c1d0df64c42064c02d0d9e1b4482d40c386d60efc365839a806f00dc05140018002108a034c00100d102e600083b2816f000406140af800226e2051c00112f90276000892c813700044ca409780020b12045c0012691021e00081748107000430f407f8002276a03ec0010dc901ee000850280ef000404340758002107a033c0011495018e00087f080b7000451c40598002203a02bc0010ffd014e000816e80470004011404f800202da023c001260d0106000895a807b00048ec4039800231ca01ac0011b0500ce00089dc804b00045644021800226aa00fc0010135005e5f7812c802300042d0400f929e00044b2827f12b10026002800914aa029a004c21f000a03140078aad0192004481e8009145e07dc0538f812052012c051829d1e4a429c1a0907314f100260028011207a2ab400384ab0eea20b42ab8371018a032481f81f70096170c0518b2108c6002481480b9233900460038005075e3bd4053400f8002001400781df0bf607dc4be400f800a0044007882e802300141ea83d9157e0044007800100c6416c82a90231afe0dac1ff8acf0eee4134401843b093a27ac20684d68023001455f8063012e0f641ea86c30022416c82a90231afe1b3c1ff802d06621dbc123849b210a16c47874011800a003e2fc80a6800b4a0400d801d000a0f7c0d8824d00fe07b401092bc800b0334940801d038e006c0128247000a003c1f6888d03da005c0e6400f80a222ac09b8011001e2a2419185f902d9003e00783a907223562008ceff00561e740088a851ad1001600d80250652033400e80250532006c12381ed039a015c04783d70282020400080cd07da4a0409b801d01ee007c9768005033a022a00fc00107da0a6427786bf0196034c00f83dd101e107c49691d91372058c0954025819a006c56e824b003a03dc0f6802500ee0a8a012c3ed011500861f6819d04be01ea00ec00100a5003e6a5839d1f79000600e800101be4252000c603003a072401e82b5001e00845ab82830001008615a896a801f0ad401a803d003a003c09d856f0392099402385dd00660c34010821f1b1e366c9408a1b01f5007602082b5003a06ec025401d803a48fc04e80410042093401982b50072012c10280250be20a944fb8375051e1e0a00ec09d007a01040108253063e093401982b506da038c00e9189040a008405780cb051a044200ec01d03760872020c09d16ae00f415a8283056a17bc02d8003056a41cc010803d01c64d9c02788a5019e2962019c03d0c060f042b980cd00fa003a000c03d001e04ec2b78265043e00d401082b50bde000c0e48047006603349408001198a25d41ce80411eb2399c7ad887d1ea9011e23c886480830994023403f8ae20db403a403d856a004a01dc3d70105))) (q (q (ReplayFast.packedGroup 5 0xc401780090076000400c8065002a054c025804f13922fbc022823b12e20c0c007403b805e00641a5402f803201940048015050a0bfc5f780a302a6004c02787f70e460c7c19a8981129e25c40bf8d5b0f461ebc427835501b610a200cc009001b00540fb4009800600bc00c800d00120094456821101fe036405a829d00220224480893b232a2902017c019001200940178031853a03fa017c009054e006c004800d03da06cc0304025800a03341534019805e07dc00680090da603fc91e8719053a019400c800f060600942d4402f83ee054c004800d03ee11e400282a70c3600bc018907317a900c615381bd04a6092c1038113011900be91e88ad00a21af4457826314562c6c383808d212a094c33b8070801b0034004802f008a054a017c00d01ae07dc004802b84a20a9a006c04b001a0a7402e400d801248f40178009054e00140fb81ed0ae600ac20b818d172e04fc91e800d00d202cc201402b854e036491e81ed00da2b74017400d853a002487d81c7016a1184070858f120201541a392870e62094c01d825b02320242004c299053603fc001805300ae007400d8053005600242b1800d061201aa004c031048e010c1c883a9001201246888d5d0bf208b2015c01b00a6015c00e833506520ccc18f80311112014c23c802b001201cc8ee805900ea02bc26a80750402228401e4073a50e219c04f4009865200c400489f700da219c020920500fd01b615e809280af157c0fb8bd5234641cc476828f0f06054a029c01b03da21ac018888904c6012a024c8e91a8d00de0098036805300a4027400383ba076c001403181fe00c40e3801d17dd00c60188051254e01241f2403180ae014448b88e500a61dcc3c6802b07be0e7400e81ed00da025c2fc82e7049a00c4140406d922e38447e0890b0612248a02bc1f7161a028a029c0431a9e33343b9878d0eee1d5c02883df21d2089404d8d0f05020b9c018404987be2a8c00683a91a8d011e05280a300a6037400789710dae019a01ac2a7003600f4192831f066a487c03a80af0dae0162012c9e112e10086010835d00d9008601a802100ae011c0128049063e01ea024c0350042015c03e8046804b00d402480250ece01b6010899e80ab040c87d846105f2015414e80be809300d40108049008e01f456540498ece01cc01ac02100ae2b1a010c021009201b41a6803c804300d44d180790c660084040848b0d0a21240c487b5010902064d1848b0596266c4d180790c660d340c4801b00ea0d3c0408841106e036c1a9899d0fd2269a040c0210b0206344d180790c661c8c297867f134a194c2498859214e485414e8fac80f3) (ReplayFast.packedGroup 4 0x23dc9004013854a001c0fb836d00b600bc01382bb0075001e009801f003207dc2c781ed000e008c06c80d3000a008451f402383ee005407f84950592003200fc01f03ee165400a802503da00ac13c80d9006a106200fc1f70b1e07b400f818d092e0b6c01e401f83da07dc2ca8015173200cc20c827900460014066801e8067454c01a8033141900d61ab80a102e100ce047809502e1007e12a80348003000400f402784aa00ca005c00100150086013802080830684010403d84aa105a01dc25502f100de000867c8063170c010402f817a0082011c001113d007600089468033496c010400f84aa0102006c001115500260008e6e800f06cc01040039d860006004801d000200143858001000a002402581530006023c1ea80bb0802001a001c0090006000406b800507da028c025815304a609340fc8203040a045c05d800f12e2037459f833500cd000600480030146004c4bf815300020a8415280ff05fe18a423c833315e60c7c19a8065001e25c4495817f02ba037446d88a112f20a0c01b82ac8013006c006800900020a8c0f681f70ae602e412584ff0af603c2006c009003207b40008247039a003413c4019801207b41268019036609845738022803300341194009800a03fc00083bd05490006000801907ed0006004803b0002)) (q (ReplayFast.packedGroup 3 0xa2002c001000e0cbc0374003800e00040088003000a00dc00b4003854e00040038011066a2bcc014807700050006000800b000e02e2000c001000a003c93682b9001a000400781ef23b60a7485384190081003e0068001000a26f419a8a810e1500360fb800700c6002e0fb801500160004002827915ba07b402f80d0801700340008005001e0004002800a801f005413c400d83da15f48ed805f0002036414c831f039a429c09880d3147d000600381f7002a003401c803f0001003607f80130c8207dc00a888903da00341848031003a003a009c1f7002a0a9c192831f066a01340f6824d0ae6004c1f2800d0a22) (ReplayFast.packedGroup 1 0xd800700020044005800300122bcc0028065009e0d3c167802d05060a7c19a831f1142011a005c00115e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27811 : (runProg 6 (evenMask 217) (s27811,get4 s27811 0) p27811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h36 h68 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R Z7779 u104 104),(R u1 Z3 1)⟩,⟨Z1048,(R (R Z4897 u8 8) u72 72),Z1048,Z1048⟩,⟨(R Z2027 u104 104),(R Z6322 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7121 u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z247,(R (R Z4004 u8 8) u72 72),Z247,Z247⟩,⟨(R u24 (R Z1205 u8 8) 24),(R Z5296 u106 106),(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u36 Z2247 36),(R Z6639 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3093,(R (R Z7246 u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4484,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1502,Z5825,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6761 u68 68) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7459 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4783 u8 8) u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,(R Z6036 u82 82),Z1791,Z1791⟩,⟨(R u36 Z2664 36),(R Z6882 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3521,(R (R Z7685 u92 92) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,Z7814,(R u65 Z26 65)⟩,⟨(R u24 Z1077 24),Z5075,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2109,(R Z6507 u104 104),Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z7151,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4044 u8 8) u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5350,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2318,Z6671,Z2318,Z2318⟩,⟨(R Z3122 u92 92),(R (R Z7265 u82 82) u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z688,(R Z4664 u106 106),Z688,Z688⟩,⟨(R u90 Z1532 90),(R Z5848 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),(R (R (R Z6822 u68 68) u92 92) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7613 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4805 u8 8) u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1827 36),Z6135,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2698 u100 100),(R (R Z6915 u82 82) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3585,(R Z7713 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R (R Z7832 u104 104) u118 118),(R u1 Z43 1)⟩,⟨Z1094,(R Z5177 u106 106),Z1094,Z1094⟩,⟨Z2145,Z6560,Z2145,Z2145⟩,⟨(R Z2991 u26 26),Z7171,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4191,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),Z5415,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,Z6708,Z2348,Z2348⟩,⟨Z3175,(R (R Z7290 u82 82) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z714,Z4712,Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5955 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6838 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R (R Z7645 u92 92) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z966,(R (R Z4836 u8 8) u72 72),Z966,Z966⟩,⟨(R Z1893 u38 38),(R Z6175 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,(R Z7009 u104 104),Z2768,Z2768⟩,⟨Z3641,(R Z7739 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3883,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1168,Z5207,Z1168,Z1168⟩,⟨Z2214,(R Z6594 u118 118),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4298,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5706,Z1469,Z1469⟩,⟨Z2377,(R Z6739 u68 68),Z2377,Z2377⟩,⟨Z3222,(R (R Z7381 u104 104) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4763 u8 8) u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R (R Z6856 u68 68) u104 104),Z2594,Z2594⟩,⟨Z3452,(R (R Z7667 u92 92) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z984,(R (R Z4881 u8 8) u72 72),Z984,Z984⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z6226 u82 82) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z7047 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3701,Z7759,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z7789 u118 118),(R u1 Z8 1)⟩,⟨Z1057,(R (R Z4901 u8 8) u72 72),Z1057,Z1057⟩,⟨(R u36 Z2036 36),(R Z6344 u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z7130 u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4020 u8 8) u72 72),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1260 u26 26),Z5304,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2254,(R Z6644 u104 104),Z2254,Z2254⟩,⟨Z3097,(R Z7251 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,Z5830,Z1509,Z1509⟩,⟨Z2476,(R Z6774 u68 68),Z2476,Z2476⟩,⟨(R u127 Z3258 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4788 u8 8) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z6067,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6891,Z2669,Z2669⟩,⟨Z3540,Z7692,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7820 u104 104),(R u65 Z30 65)⟩,⟨Z1081,Z5134,Z1081,Z1081⟩,⟨(R Z2131 u106 106),Z6534,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R Z7155 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨Z1341,Z5367,Z1341,Z1341⟩,⟨Z2328,Z6679,Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4676,Z694,Z694⟩,⟨(R u90 Z1537 90),Z5856,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2525 113),(R (R Z6826 u68 68) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7617 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,(R (R Z4809 u8 8) u72 72),Z917,Z917⟩,⟨(R u36 Z1831 36),(R Z6144 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2705 49),(R Z6964 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,(R Z7717 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z7838 u118 118),(R u65 Z68 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5189,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2149,Z6568,Z2149,Z2149⟩,⟨Z3002,(R Z7178 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4232,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1399,Z5461,Z1399,Z1399⟩,⟨Z2354,(R (R Z6719 u68 68) u92 92),Z2354,Z2354⟩,⟨Z3189,(R Z7333 u92 92),Z3189,Z3189⟩⟩,⟨⟨Z718,Z4724,Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5963 u68 68) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6843 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7649 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4847 u8 8) u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1900 102),(R Z6196 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),(R Z7019 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3661,Z7744,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3978 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z5243,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2223,(R Z6602 u104 104),Z2223,Z2223⟩,⟨(R u127 Z3056 127),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4312,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,Z5738,Z1479,Z1479⟩,⟨(R u102 Z2388 102),(R (R Z6746 u68 68) u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3228 u118 118),Z7417,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4767 u8 8) u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6007 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6865 u68 68) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R (R Z7671 u92 92) u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u24 Z988 24),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1978,Z6250,Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z7067,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3710,(R Z7764 u118 118),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7795,(R u1 Z18 1)⟩,⟨Z1064,Z5060,Z1064,Z1064⟩,⟨Z2083,Z6439,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z7135 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z290,(R (R Z4028 u8 8) u72 72),Z290,Z290⟩,⟨(R u90 Z1267 90),Z5312,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2274,(R Z6651 u104 104),Z2274,Z2274⟩,⟨Z3108,(R Z7256 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5837,Z1516,Z1516⟩,⟨Z2493,(R Z6784 u68 68),Z2493,Z2493⟩,⟨(R u127 Z3263 127),(R (R Z7571 u92 92) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4794 u8 8) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1819 36),Z6099,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2684,(R (R Z6905 u82 82) u92 92),Z2684,Z2684⟩,⟨Z3551,Z7696,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7824 u104 104),Z35⟩,⟨Z1086,Z5144,Z1086,Z1086⟩,⟨Z2137,(R Z6542 u104 104),Z2137,Z2137⟩,⟨Z2976,Z7159,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5372,Z1355,Z1355⟩,⟨Z2339,Z6687,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z7279 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,Z4688,Z702,Z702⟩,⟨Z1541,Z5864,Z1541,Z1541⟩,⟨(R u113 Z2529 113),(R Z6830 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z7634 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z948,(R (R Z4826 u8 8) u72 72),Z948,Z948⟩,⟨(R u36 Z1835 36),Z6155,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2719 49),(R Z6977 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,Z7729,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,Z7845,(R u1 Z91 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5196,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2153,(R Z6576 u104 104),Z2153,Z2153⟩,⟨(R Z3012 u106 106),(R Z7185 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z486 76),Z4256,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5638,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2361,(R Z6723 u68 68),Z2361,Z2361⟩,⟨Z3197,(R Z7346 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z723,(R (R Z4752 u8 8) u72 72),Z723,Z723⟩,⟨(R u24 Z1623 24),(R (R Z5983 u68 68) u92 92),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2548 49),(R Z6847 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3373,(R Z7654 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4854 u8 8) u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1923,(R (R Z6206 u82 82) u104 104),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z7032 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7750 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3986 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1186 24),Z5256,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2237,Z6612,Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5751,Z1490,Z1490⟩,⟨Z2401,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z7429 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4772 u8 8) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z6015 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6870 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z7677 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z4889 u8 8) u72 72),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2001,(R Z6266 u104 104),Z2001,Z2001⟩,⟨Z2860,(R Z7112 u92 92),Z2860,Z2860⟩,⟨Z3722,(R Z7768 u118 118),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R Z7800 u104 104),(R u65 Z22 65)⟩,⟨Z1072,Z5069,Z1072,Z1072⟩,⟨Z2104,(R Z6460 u92 92),Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R Z7143 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4036 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u90 Z1320 90),Z5324,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6660,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3118,(R Z7260 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),(R Z5843 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2504 u104 104),(R (R Z6818 u68 68) u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),(R Z7595 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4798 u8 8) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1823 36),Z6112,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2694 u100 100),(R (R Z6910 u82 82) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3561,(R Z7703 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R (R Z7828 u104 104) u118 118),(R u1 Z39 1)⟩,⟨(R u24 Z1090 24),Z5168,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2141,Z6548,Z2141,Z2141⟩,⟨(R Z2987 u26 26),Z7166,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1367,(R Z5401 u106 106),Z1367,Z1367⟩,⟨Z2343,Z6699,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z7286 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,Z4700,Z708,Z708⟩,⟨Z1546,Z5915,Z1546,Z1546⟩,⟨(R u113 Z2533 113),(R Z6834 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R Z7640 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z952,(R (R Z4832 u8 8) u72 72),Z952,Z952⟩,⟨(R u36 Z1839 36),Z6166,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2744 113),(R Z6994 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z7735,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R Z7851 u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z1133 24),Z5202,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2162,Z6587,Z2162,Z2162⟩,⟨(R u63 Z3025 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4268,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1454,Z5683,Z1454,Z1454⟩,⟨(R Z2370 u38 38),(R (R Z6731 u68 68) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3209,(R Z7377 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4757 u8 8) u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1655 u92 92),(R Z5992 u68 68),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2569 113),(R Z6852 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R (R Z7658 u92 92) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z979,(R (R Z4858 u8 8) u72 72),Z979,Z979⟩,⟨(R u102 Z1968 102),(R Z6219 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),(R Z7042 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3690,Z7754,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3992 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1193 24),Z5267,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2242,Z6627,Z2242,Z2242⟩,⟨Z3086,(R (R Z7241 u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4452,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1496,(R Z5820 u106 106),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6756 u68 68) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7449,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4778 u8 8) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R (R Z6023 u68 68) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6878 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7681 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z1023,(R (R Z4893 u8 8) u72 72),Z1023,Z1023⟩,⟨Z2016,(R Z6286 u118 118),Z2016,Z2016⟩,⟨(R u24 Z2875 24),(R (R Z7116 u92 92) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3739,Z7775,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3747,(R (R Z7780 u104 104) u118 118),(R u1 Z4 1)⟩,⟨Z1051,(R (R Z4898 u8 8) u72 72),Z1051,Z1051⟩,⟨(R Z2028 u104 104),(R Z6323 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z7126 u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4006 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 (R Z1208 u8 8) 24),(R Z5297 u106 106),(R u24 (R Z1208 u8 8) 24),(R u24 (R Z1208 u8 8) 24)⟩,⟨Z2248,(R Z6640 u104 104),Z2248,Z2248⟩,⟨Z3094,(R Z7247 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4488 u106 106),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1503,Z5826,Z1503,Z1503⟩,⟨Z2454,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z7461 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4784 u8 8) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z6038,Z1808,Z1808⟩,⟨Z2665,(R Z6884 u82 82),Z2665,Z2665⟩,⟨Z3524,(R (R Z7687 u92 92) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,(R Z7815 u118 118),(R u65 Z27 65)⟩,⟨(R u24 Z1078 24),(R Z5081 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2121,Z6511,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7152 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4046 u8 8) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5362,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2319,Z6672,Z2319,Z2319⟩,⟨(R Z3123 u92 92),(R (R Z7272 u82 82) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z689,(R Z4665 u106 106),Z689,Z689⟩,⟨(R u90 Z1533 90),(R Z5849 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),(R (R Z6823 u68 68) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z7614 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z887,(R (R (R Z4806 u8 8) u72 72) u106 106),Z887,Z887⟩,⟨(R u36 Z1828 36),Z6136,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2699 u100 100),(R Z6925 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3589,(R Z7714 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,Z7833,(R u1 Z44 1)⟩,⟨Z1095,Z5178,Z1095,Z1095⟩,⟨Z2146,(R Z6563 u118 118),Z2146,Z2146⟩,⟨Z2992,(R Z7172 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z455,Z4192,Z455,Z455⟩,⟨(R Z1390 u92 92),Z5416,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2349,(R Z6711 u118 118),Z2349,Z2349⟩,⟨Z3177,(R Z7291 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z715,Z4716,Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5959 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6839 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7646 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z967,(R (R Z4837 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1894 u38 38),(R Z6176 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R Z7016 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3642,Z7740,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3884,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1176 u88 88),Z5211,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,(R Z6596 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4300,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,Z5726,Z1470,Z1470⟩,⟨(R u102 Z2382 102),(R (R Z6741 u68 68) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3224 u118 118),(R Z7382 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4764 u8 8) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6002 u68 68) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z6861 u68 68) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R (R Z7668 u92 92) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z985,(R (R Z4882 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6228 u82 82) u118 118),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2846 127),(R Z7048 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3703,Z7760,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7791,(R u1 Z9 1)⟩,⟨Z1058,(R (R Z4902 u8 8) u72 72),Z1058,Z1058⟩,⟨Z2038,Z6411,Z2038,Z2038⟩,⟨Z2912,Z7131,Z2912,Z2912⟩⟩,⟨⟨Z281,(R (R (R Z4022 u8 8) u72 72) u106 106),Z281,Z281⟩,⟨(R u90 Z1262 90),Z5308,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2256 36),(R (R Z6646 u104 104) u118 118),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3099,(R Z7252 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),Z4504,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5831,Z1510,Z1510⟩,⟨Z2477,(R Z6776 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z7473 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4791 u8 8) u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1814 u100 100),(R Z6075 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,(R Z6894 u104 104),Z2678,Z2678⟩,⟨Z3546,Z7693,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R (R Z7821 u104 104) u118 118),(R u65 Z31 65)⟩,⟨Z1082,Z5135,Z1082,Z1082⟩,⟨(R Z2133 u106 106),Z6535,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,(R (R Z7156 u104 104) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5369,Z1343,Z1343⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4678,Z695,Z695⟩,⟨(R u90 Z1538 90),Z5857,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2526 113),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z7629,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z922,(R (R Z4810 u8 8) u72 72),Z922,Z922⟩,⟨(R u36 Z1832 36),Z6147,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2706 49),(R Z6972 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,Z7724,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7839,(R u65 Z70 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5191,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2150,Z6570,Z2150,Z2150⟩,⟨(R u90 Z3004 90),(R (R Z7181 u82 82) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4240,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1401,Z5463,Z1401,Z1401⟩,⟨Z2355,(R Z6720 u68 68),Z2355,Z2355⟩,⟨Z3194,(R Z7334 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z719,Z4728,Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5964 u68 68) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6844 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,(R (R Z7650 u92 92) u118 118),Z3353,Z3353⟩⟩,⟨⟨Z972,(R (R Z4851 u8 8) u72 72),Z972,Z972⟩,⟨(R u102 Z1901 102),(R Z6198 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),(R (R Z7020 u104 104) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3665,Z7747,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3980 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z5244,Z1181,Z1181⟩,⟨Z2224,(R Z6603 u104 104),Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5743,Z1480,Z1480⟩,⟨(R u102 Z2389 102),(R Z6747 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3229 u118 118),Z7422,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4768 u8 8) u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6866 u68 68) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R (R Z7672 u92 92) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u24 Z989 24),(R (R (R Z4886 u8 8) u72 72) u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1980,Z6254,Z1980,Z1980⟩,⟨(R u127 Z2852 127),Z7081,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,Z7765,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7797 u104 104),(R u65 Z19 65)⟩,⟨Z1065,Z5061,Z1065,Z1065⟩,⟨Z2084,(R Z6455 u92 92),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z7136,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4030 u8 8) u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1268 90),Z5315,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u76 Z2275 76),Z6655,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3109,(R Z7257 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),Z4632,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R Z5838 u106 106),Z1520,Z1520⟩,⟨(R Z2501 u104 104),(R (R Z6786 u68 68) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3264,(R Z7573 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4795 u8 8) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1820 36),(R Z6103 u82 82),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2686,(R Z6906 u82 82),Z2686,Z2686⟩,⟨Z3553,(R Z7698 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R (R Z7825 u104 104) u118 118),(R u1 Z36 1)⟩,⟨(R u24 Z1087 24),Z5145,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2138,(R Z6543 u104 104),Z2138,Z2138⟩,⟨Z2977,(R Z7161 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),Z4172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z5393,Z1356,Z1356⟩,⟨Z2340,Z6688,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R Z7282 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z703,Z4692,Z703,Z703⟩,⟨(R u90 Z1543 90),Z5865,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2530 113),(R Z6831 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R (R Z7636 u92 92) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z949,(R (R Z4827 u8 8) u72 72),Z949,Z949⟩,⟨(R u36 Z1836 36),Z6156,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2738 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z7730 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R Z7848 u118 118),(R u1 Z92 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5197,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2154,Z6580,Z2154,Z2154⟩,⟨Z3018,(R (R Z7186 u82 82) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4262,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5656 u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2364,(R (R Z6724 u68 68) u104 104),Z2364,Z2364⟩,⟨Z3198,(R Z7355 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4753 u8 8) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u24 Z1624 24),(R (R Z5984 u68 68) u92 92),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2549 49),(R (R Z6849 u68 68) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7655 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4855 u8 8) u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1955 102),(R (R Z6207 u82 82) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2815 63),(R Z7034 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,(R Z7751 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3987 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1187 24),Z5257,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2238,Z6616,Z2238,Z2238⟩,⟨Z3071,(R (R Z7237 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4368,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5817 u106 106),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6753 u68 68) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7437 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4773 u8 8) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R Z6018 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6873 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R Z7678 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R Z4890 u8 8) u72 72),(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨Z2002,(R Z6267 u104 104),Z2002,Z2002⟩,⟨(R u24 Z2863 24),(R Z7113 u92 92),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3726,(R Z7769 u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R (R Z7801 u104 104) u118 118),(R u65 Z23 65)⟩,⟨Z1074,Z5070,Z1074,Z1074⟩,⟨Z2105,(R (R Z6467 u92 92) u104 104),Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z7144,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R (R Z4038 u8 8) u72 72),Z300,Z300⟩,⟨(R u90 Z1321 90),Z5326,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z6663,Z2295,Z2295⟩,⟨(R Z3119 u92 92),(R Z7262 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1528,(R Z5844 u106 106),Z1528,Z1528⟩,⟨(R Z2505 u104 104),(R (R Z6819 u68 68) u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),Z7596,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4800 u8 8) u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1824 36),(R Z6124 u92 92),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2695,(R Z6912 u82 82),Z2695,Z2695⟩,⟨Z3572,Z7704,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R Z7829 u104 104),(R u1 Z40 1)⟩,⟨(R u24 Z1091 24),(R Z5173 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2142,Z6551,Z2142,Z2142⟩,⟨(R Z2988 u26 26),(R Z7168 u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5409,Z1381,Z1381⟩,⟨Z2344,Z6700,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7287 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,Z4701,Z709,Z709⟩,⟨Z1550,Z5931,Z1550,Z1550⟩,⟨(R u113 Z2534 113),(R Z6835 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7641 u92 92) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z960,(R (R Z4833 u8 8) u72 72),Z960,Z960⟩,⟨Z1871,Z6167,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6999 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,Z7736,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7852 u118 118),(R u65 Z128 65)⟩,⟨Z1141,Z5204,Z1141,Z1141⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z7199 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4270,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1456,(R Z5692 u106 106),Z1456,Z1456⟩,⟨(R Z2372 u38 38),(R (R Z6736 u68 68) u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3210,(R Z7378 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4760 u8 8) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),(R Z5994 u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2570 113),(R Z6853 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z7659 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z981 24),(R (R (R Z4876 u8 8) u72 72) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6220 u82 82),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u127 Z2834 127),(R Z7043 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3694,Z7755,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3998 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),Z5288,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2243,(R Z6631 u104 104),Z2243,Z2243⟩,⟨Z3087,(R Z7243 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4456,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1497,(R Z5821 u106 106),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7451 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4780 u8 8) u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1770 36),(R (R Z6024 u68 68) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2635 113),(R (R Z6879 u68 68) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7682 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1025,(R (R Z4894 u8 8) u72 72),Z1025,Z1025⟩,⟨Z2022,Z6290,Z2022,Z2022⟩,⟨(R u24 Z2878 24),(R Z7117 u92 92),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3742,(R Z7776 u104 104),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R Z7781 u104 104),(R u1 Z5 1)⟩,⟨Z1052,(R (R Z4899 u8 8) u72 72),Z1052,Z1052⟩,⟨Z2029,Z6336,Z2029,Z2029⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7128,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4008 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1235,Z5299,Z1235,Z1235⟩,⟨(R u36 Z2250 36),(R Z6642 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3095,(R Z7248 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨Z1504,Z5827,Z1504,Z1504⟩,⟨Z2465,(R (R Z6763 u68 68) u82 82),Z2465,Z2465⟩,⟨(R u127 Z3255 127),(R Z7469 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4786 u8 8) u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1809,(R Z6056 u92 92),Z1809,Z1809⟩,⟨(R u36 Z2666 36),(R Z6889 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3525,Z7688,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7817 u118 118),(R u65 Z28 65)⟩,⟨(R u24 Z1079 24),Z5087,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2122,Z6519,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7153 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4048 u8 8) u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5365,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2326,Z6675,Z2326,Z2326⟩,⟨Z3124,(R (R Z7273 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z690,(R Z4668 u106 106),Z690,Z690⟩,⟨Z1534,Z5853,Z1534,Z1534⟩,⟨(R u49 Z2518 49),(R (R Z6824 u68 68) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7615 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4807 u8 8) u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1829 36),Z6140,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2700,(R Z6939 u104 104),Z2700,Z2700⟩,⟨Z3591,(R Z7715 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7835 u118 118),(R u1 Z45 1)⟩,⟨Z1096,Z5183,Z1096,Z1096⟩,⟨Z2147,(R Z6564 u118 118),Z2147,Z2147⟩,⟨(R u90 Z2995 90),(R (R Z7176 u82 82) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨(R Z1392 u92 92),Z5450,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2351,(R Z6713 u68 68),Z2351,Z2351⟩,⟨Z3182,(R (R Z7292 u82 82) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z716,Z4718,Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z6841 u68 68) u104 104),Z2541,Z2541⟩,⟨Z3326,(R Z7647 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z969,(R (R Z4838 u8 8) u72 72),Z969,Z969⟩,⟨(R Z1896 u38 38),(R Z6191 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2775,(R Z7017 u104 104),Z2775,Z2775⟩,⟨Z3651,(R Z7741 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R Z1177 u88 88),Z5219,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2218,Z6599,Z2218,Z2218⟩,⟨(R u127 Z3050 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4304,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z5728,Z1471,Z1471⟩,⟨(R u102 Z2383 102),(R Z6742 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3225 u118 118),Z7392,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4765 u8 8) u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6003 u68 68) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z6863 u68 68) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R (R Z7669 u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z986,(R (R (R Z4883 u8 8) u72 72) u106 106),Z986,Z986⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6231 u82 82),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R Z7049 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3704,(R Z7761 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7792 u118 118),(R u1 Z12 1)⟩,⟨Z1059,(R (R Z4903 u8 8) u72 72),Z1059,Z1059⟩,⟨(R u36 Z2047 36),Z6412,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2914 49),Z7132,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),Z5309,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2259 36),(R (R Z6647 u104 104) u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3100,(R Z7253 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,Z5833,Z1514,Z1514⟩,⟨Z2478,(R (R Z6781 u68 68) u92 92),Z2478,Z2478⟩,⟨(R u127 Z3260 127),Z7485,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1815 u100 100),Z6083,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6900,Z2680,Z2680⟩,⟨Z3547,Z7694,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7822 u104 104),(R u65 Z32 65)⟩,⟨Z1083,(R Z5141 u106 106),Z1083,Z1083⟩,⟨(R Z2134 u106 106),Z6539,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,(R Z7157 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,Z5370,Z1344,Z1344⟩,⟨Z2330,(R Z6683 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z696,Z4680,Z696,Z696⟩,⟨(R u90 Z1539 90),Z5858,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2527 113),(R (R Z6828 u68 68) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7631,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z940,(R (R Z4811 u8 8) u72 72),Z940,Z940⟩,⟨(R u36 Z1833 36),Z6148,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2707 49),(R Z6973 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,Z7726,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3868,(R Z7840 u118 118),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5193,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2151,(R Z6574 u104 104),Z2151,Z2151⟩,⟨(R u90 Z3006 90),(R Z7183 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4252,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1403,Z5626,Z1403,Z1403⟩,⟨Z2358,(R Z6721 u68 68),Z2358,Z2358⟩,⟨Z3195,(R (R Z7336 u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z720,Z4732,Z720,Z720⟩,⟨Z1606,(R Z5966 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z6845 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7651 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z973,(R (R (R Z4852 u8 8) u72 72) u106 106),Z973,Z973⟩,⟨(R u102 Z1905 102),(R Z6200 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R Z7021 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3666,(R Z7748 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3982 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1183 24),Z5246,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2230,(R Z6604 u104 104),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4352,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z5746,Z1481,Z1481⟩,⟨(R u102 Z2394 102),(R (R Z6748 u68 68) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),(R Z7424 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4769 u8 8) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6011 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R (R (R Z6867 u68 68) u104 104) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7673 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R Z4887 u8 8) u72 72) u106 106),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z1989,Z6255,Z1989,Z1989⟩,⟨Z2855,(R Z7108 u92 92),Z2855,Z2855⟩,⟨Z3718,(R Z7766 u118 118),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7798 u104 104),(R u65 Z20 65)⟩,⟨Z1070,Z5062,Z1070,Z1070⟩,⟨Z2089,(R Z6456 u92 92),Z2089,Z2089⟩,⟨(R u113 Z2940 113),(R Z7138 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4032 u8 8) u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1273,Z5316,Z1273,Z1273⟩,⟨(R u76 Z2278 76),Z6656,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3111,(R (R Z7258 u82 82) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1522 u26 26),(R Z5839 u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2502 u104 104),(R (R Z6791 u68 68) u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7581 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4796 u8 8) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),(R Z6104 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2688,(R Z6907 u82 82),Z2688,Z2688⟩,⟨Z3555,Z7700,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R Z7826 u104 104),(R u1 Z37 1)⟩,⟨(R u24 Z1088 24),Z5147,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2139,(R Z6544 u104 104),Z2139,Z2139⟩,⟨Z2979,Z7162,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),Z4176,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5399 u106 106),Z1364,Z1364⟩,⟨Z2341,Z6691,Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R Z7284 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z704,Z4694,Z704,Z704⟩,⟨(R u90 Z1544 90),Z5870,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2531 113),(R (R Z6832 u68 68) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7638 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z950,(R (R Z4830 u8 8) u72 72),Z950,Z950⟩,⟨(R u36 Z1837 36),Z6159,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2739 113),(R Z6985 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,Z7731,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R Z7849 u118 118),(R u1 Z104 1)⟩,⟨Z1129,Z5200,Z1129,Z1129⟩,⟨Z2155,Z6583,Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R Z7191 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4264,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨Z2367,(R Z6727 u68 68),Z2367,Z2367⟩,⟨Z3200,Z7357,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4755 u8 8) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R Z5990 u68 68),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z6850 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3376,(R Z7656 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4856 u8 8) u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1957 102),(R (R Z6208 u82 82) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2823 63),(R Z7036 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3684,(R (R Z7752 u104 104) u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3988 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1189 24),Z5264,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2240,Z6619,Z2240,Z2240⟩,⟨Z3075,(R Z7238 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u76 Z595 76),Z4440,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1494,(R Z5818 u106 106),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6754 u68 68) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7442 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4776 u8 8) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1757 102),(R Z6019 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2632 113),(R Z6875 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z7679 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R Z4891 u8 8) u72 72),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2003,Z6278,Z2003,Z2003⟩,⟨Z2871,(R Z7114 u92 92),Z2871,Z2871⟩,⟨Z3733,Z7770,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7802 u104 104),(R u65 Z24 65)⟩,⟨Z1075,Z5071,Z1075,Z1075⟩,⟨Z2107,Z6495,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z7145 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4040 u8 8) u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),Z5341,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2300,Z6664,Z2300,Z2300⟩,⟨(R Z3120 u92 92),(R (R Z7263 u82 82) u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z669,(R Z4652 u106 106),Z669,Z669⟩,⟨Z1530,(R Z5845 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2510 49),(R (R Z6820 u68 68) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),(R Z7605 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4801 u8 8) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1825 36),Z6131,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2696 u100 100),(R Z6913 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3577,(R Z7705 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7830 u104 104) u118 118),(R u1 Z41 1)⟩,⟨(R u24 Z1092 24),(R Z5174 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2143,Z6555,Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z7169,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4189,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5412,Z1382,Z1382⟩,⟨Z2345,(R Z6703 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,Z4704,Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5934,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6836 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7642 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z961,(R (R Z4834 u8 8) u72 72),Z961,Z961⟩,⟨Z1885,Z6168,Z1885,Z1885⟩,⟨(R Z2750 u118 118),(R Z7002 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3637,Z7737,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,Z5205,Z1155,Z1155⟩,⟨Z2191,Z6590,Z2191,Z2191⟩,⟨(R u63 Z3036 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,(R Z4286 u106 106),Z512,Z512⟩,⟨Z1464,Z5693,Z1464,Z1464⟩,⟨(R Z2373 u38 38),(R Z6737 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3215,(R Z7379 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5995 u68 68),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2575 113),(R (R Z6854 u68 68) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R (R Z7660 u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4879 u8 8) u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6222 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z7044 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R Z7757 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4000 u8 8) u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1197 24),(R Z5292 u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u36 Z2244 36),(R Z6635 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3091,(R Z7244 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4460,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1499,Z5823,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6759 u68 68) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z7452,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R (R Z4781 u8 8) u72 72),Z758,Z758⟩,⟨(R u36 Z1773 36),(R Z6027 u68 68),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2636 113),(R Z6880 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R (R Z7683 u92 92) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z1045,(R (R Z4895 u8 8) u72 72),Z1045,Z1045⟩,⟨(R Z2024 u104 104),Z6311,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2880,Z7118,Z2880,Z2880⟩,⟨Z3743,(R Z7777 u104 104),Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,Z7788,(R u1 Z6 1)⟩,⟨Z1053,(R (R Z4900 u8 8) u72 72),Z1053,Z1053⟩,⟨(R u36 Z2035 36),Z6339,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7129,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4018 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),Z5301,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2253 36),(R Z6643 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3096,(R (R Z7250 u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),Z4496,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,Z5828,Z1508,Z1508⟩,⟨Z2475,(R (R Z6767 u68 68) u92 92),Z2475,Z2475⟩,⟨(R u127 Z3257 127),(R Z7470 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4787 u8 8) u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),Z6063,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2667 36),Z6890,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3536,(R Z7690 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R Z7819 u104 104),(R u65 Z29 65)⟩,⟨(R u24 Z1080 24),(R Z5131 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2130 u106 106),Z6523,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,(R Z7154 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5366 u106 106),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2327,Z6676,Z2327,Z2327⟩,⟨(R u63 Z3126 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,(R Z4672 u106 106),Z691,Z691⟩,⟨Z1535,Z5855,Z1535,Z1535⟩,⟨(R u49 Z2524 49),(R (R Z6825 u68 68) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4808 u8 8) u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1830 36),(R Z6143 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2701 49),(R Z6944 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R (R Z7716 u104 104) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7836,(R u65 Z66 65)⟩,⟨Z1110,Z5186,Z1110,Z1110⟩,⟨Z2148,Z6567,Z2148,Z2148⟩,⟨(R u90 Z2998 90),(R Z7177 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4224,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨Z2352,(R (R Z6714 u68 68) u82 82),Z2352,Z2352⟩,⟨Z3183,(R Z7325 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z717,Z4720,Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5962 u68 68) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6842 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7648 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z970,(R (R Z4846 u8 8) u72 72),Z970,Z970⟩,⟨(R u102 Z1899 102),(R Z6195 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R Z7018 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3652,Z7742,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3970,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1179 u88 88),Z5235,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,⟨(R u127 Z3051 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4310,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R Z5737 u106 106),Z1478,Z1478⟩,⟨Z2384,(R Z6744 u68 68),Z2384,Z2384⟩,⟨(R Z3227 u118 118),Z7413,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4766 u8 8) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6004 u68 68) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6864 u68 68) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7670 u92 92) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u24 Z987 24),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z7052 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3706,Z7762,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R Z7794 u118 118),(R u1 Z15 1)⟩,⟨Z1063,Z5057,Z1063,Z1063⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6423 u104 104),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u49 Z2920 49),Z7133,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4026 u8 8) u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1265 90),Z5311,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2265 u12 12),(R Z6649 u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3105,(R (R Z7255 u82 82) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z647 79),(R Z4624 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,Z5834,Z1515,Z1515⟩,⟨Z2479,(R Z6783 u68 68),Z2479,Z2479⟩,⟨(R u127 Z3261 127),(R Z7486 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4793 u8 8) u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,Z6091,Z1817,Z1817⟩,⟨Z2682,(R Z6902 u82 82),Z2682,Z2682⟩,⟨Z3550,(R Z7695 u118 118),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z7823 u104 104),(R u65 Z34 65)⟩,⟨Z1085,Z5143,Z1085,Z1085⟩,⟨Z2135,(R Z6541 u104 104),Z2135,Z2135⟩,⟨Z2971,Z7158,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z426 1),(R Z4164 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,Z5371,Z1350,Z1350⟩,⟨Z2338,(R Z6684 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z7278 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,Z4684,Z697,Z697⟩,⟨Z1540,Z5859,Z1540,Z1540⟩,⟨(R u113 Z2528 113),(R Z6829 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z7633 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z941,(R (R Z4812 u8 8) u72 72),Z941,Z941⟩,⟨(R u36 Z1834 36),Z6152,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2712 49),(R (R Z6975 u92 92) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3614,Z7727,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7842 u118 118),Z88⟩,⟨(R (R Z1126 u88 88) u118 118),Z5195,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2152,(R Z6575 u104 104),Z2152,Z2152⟩,⟨(R u90 Z3009 90),(R Z7184 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4254,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1412,Z5628,Z1412,Z1412⟩,⟨Z2360,(R Z6722 u68 68),Z2360,Z2360⟩,⟨Z3196,(R Z7339 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z722,(R (R Z4751 u8 8) u72 72),Z722,Z722⟩,⟨(R u24 Z1617 24),(R (R Z5982 u68 68) u92 92),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2547 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R (R Z7653 u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z974,(R (R Z4853 u8 8) u72 72),Z974,Z974⟩,⟨Z1912,(R Z6204 u82 82),Z1912,Z1912⟩,⟨Z2806,(R Z7029 u118 118),Z2806,Z2806⟩,⟨Z3668,(R Z7749 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3984 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1184 24),Z5247,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2236,Z6611,Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4356,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z5749,Z1482,Z1482⟩,⟨(R Z2397 u106 106),(R (R Z6749 u68 68) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z7427 u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4771 u8 8) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6012 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6868 u68 68) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z7674 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z4888 u8 8) u72 72) u106 106),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z1998,Z6262,Z1998,Z1998⟩,⟨Z2859,(R (R Z7111 u92 92) u104 104),Z2859,Z2859⟩,⟨Z3719,Z7767,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7799 u104 104),(R u65 Z21 65)⟩,⟨Z1071,(R Z5066 u106 106),Z1071,Z1071⟩,⟨Z2096,(R Z6459 u92 92),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z7139,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4034 u8 8) u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1287,Z5323,Z1287,Z1287⟩,⟨(R u76 Z2287 76),Z6659,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3114,(R Z7259 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u26 26),(R Z5841 u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2503,(R Z6817 u68 68),Z2503,Z2503⟩,⟨(R u63 Z3267 63),(R Z7590 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4797 u8 8) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),Z6106,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2691,(R Z6908 u82 82),Z2691,Z2691⟩,⟨Z3560,Z7702,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R Z7827 u104 104),(R u1 Z38 1)⟩,⟨(R u24 Z1089 24),Z5166,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2140,Z6547,Z2140,Z2140⟩,⟨Z2986,Z7163,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5400 u106 106),Z1366,Z1366⟩,⟨Z2342,(R Z6696 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4696,Z705,Z705⟩,⟨(R u90 Z1545 90),Z5872,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),(R Z6833 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z7639 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z951,(R (R (R Z4831 u8 8) u72 72) u106 106),Z951,Z951⟩,⟨(R u36 Z1838 36),(R Z6164 u118 118),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2743 113),(R Z6990 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R Z7734 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,Z7850,(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),(R Z5201 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2156,Z6584,Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z7192 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4266,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1452,Z5660,Z1452,Z1452⟩,⟨(R Z2369 u38 38),(R (R Z6729 u68 68) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R Z7370 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4756 u8 8) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5991 u68 68),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2551 49),(R Z6851 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z7657 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z978,(R (R Z4857 u8 8) u72 72),Z978,Z978⟩,⟨(R u102 Z1959 102),(R Z6215 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2824 63),(R (R Z7041 u82 82) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3686,(R Z7753 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3990 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1191 24),Z5265,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2241,(R Z6624 u118 118),Z2241,Z2241⟩,⟨Z3085,(R Z7239 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z604 76),Z4448,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1495,(R Z5819 u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6755 u68 68) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7446 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6020 u68 68),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z6876 u68 68) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R (R Z7680 u92 92) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R Z4892 u8 8) u72 72),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2015,Z6280,Z2015,Z2015⟩,⟨(R u24 Z2872 24),(R Z7115 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3735,(R Z7774 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7804,(R u65 Z25 65)⟩,⟨Z1076,Z5072,Z1076,Z1076⟩,⟨Z2108,Z6496,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z7146,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4042 u8 8) u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1333 90),(R Z5345 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2312,(R Z6667 u118 118),Z2312,Z2312⟩,⟨(R Z3121 u92 92),(R Z7264 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z671,(R Z4660 u106 106),Z671,Z671⟩,⟨(R u90 Z1531 90),(R Z5846 u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2511 49),(R (R Z6821 u68 68) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z7612 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4802 u8 8) u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1826 36),Z6132,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2697 u100 100),(R Z6914 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3581,Z7709,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7831 u104 104),(R u1 Z42 1)⟩,⟨Z1093,(R Z5176 u106 106),Z1093,Z1093⟩,⟨Z2144,Z6559,Z2144,Z2144⟩,⟨(R Z2990 u26 26),(R Z7170 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),Z5413,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,Z6707,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z7289 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,Z4708,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5939,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6837 u68 68) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7643 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z965,(R (R Z4835 u8 8) u72 72),Z965,Z965⟩,⟨(R Z1892 u38 38),(R Z6170 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,(R Z7007 u118 118),Z2755,Z2755⟩,⟨Z3639,Z7738,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z5206,Z1167,Z1167⟩,⟨Z2212,Z6591,Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z7217 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4288 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,Z5704,Z1465,Z1465⟩,⟨(R u102 Z2376 102),(R Z6738 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3216,(R Z7380 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4762 u8 8) u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1659,(R Z5999 u68 68),Z1659,Z1659⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6855 u68 68),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3451,(R Z7662 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4880 u8 8) u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6223 u82 82),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z7046 u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3699,Z7758,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4002 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),(R Z5294 u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2245,(R Z6636 u104 104),Z2245,Z2245⟩,⟨Z3092,(R Z7245 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4468,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1500,Z5824,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6760 u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7454 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4782 u8 8) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1782,(R Z6028 u68 68),Z1782,Z1782⟩,⟨Z2647,(R (R Z6881 u68 68) u118 118),Z2647,Z2647⟩,⟨Z3517,(R Z7684 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z1046,(R (R Z4896 u8 8) u72 72),Z1046,Z1046⟩,⟨(R Z2025 u104 104),Z6314,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7120,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3745,(R Z7778 u104 104),Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27811 ok27811)
